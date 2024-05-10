namespace RegexMatcher

inductive Regex (α : Type)
  | zero : Regex α
  | one  : Regex α
  | char : α → Regex α
  | plus : Regex α → Regex α → Regex α
  | cat  : Regex α → Regex α → Regex α
  | star : Regex α → Regex α

namespace Regex

inductive Matches {α : Type} : Regex α → List α → Prop
  | one : Matches .one []
  | char (a : α) : Matches (.char a) [a]
  | plusL  {r s w}     : Matches r w  → Matches (.plus r s) w
  | plusR  {r s w}     : Matches s w  → Matches (.plus r s) w
  | cat    {r s w₁ w₂} : Matches r w₁ → Matches s w₂ → Matches (.cat r s) (w₁ ++ w₂)
  | starNil  {r}       : Matches (.star r) []
  | starCons {r a w₁ w₂} :
      Matches r (a :: w₁) → Matches (.star r) w₂ → Matches (.star r) (a :: (w₁ ++ w₂))

variable {α : Type}

def null : Regex α → Bool
  | .zero => false
  | .one  => true
  | .char _ => false
  | .plus r s => null r || null s
  | .cat  r s => null r && null s
  | .star _   => true

def isZero : Regex α → Bool
  | .zero => true
  | _     => false

def isOne : Regex α → Bool
  | .one => true
  | _    => false

def smartPlus (r s : Regex α) : Regex α :=
  if isZero r then s
  else if isZero s then r
  else .plus r s

def smartCat (r s : Regex α) : Regex α :=
  if isZero r then .zero
  else if isZero s then .zero
  else if isOne r then s
  else if isOne s then r
  else .cat r s

section
variable [DecidableEq α]

def deriv (a : α) : Regex α → Regex α
  | .zero     => .zero
  | .one      => .zero
  | .char b   => if a = b then .one else .zero
  | .plus r s => smartPlus (deriv a r) (deriv a s)
  | .cat  r s =>
      if null r
        then smartPlus (smartCat (deriv a r) s) (deriv a s)
        else smartCat (deriv a r) s
  | .star r   => smartCat (deriv a r) (.star r)

def match_ : Regex α → List α → Bool
  | r, []      => null r
  | r, a :: w  => match_ (deriv a r) w

end

theorem isZero_iff (r : Regex α) : isZero r = true ↔ r = .zero := by
  cases r <;> simp [isZero]

theorem isOne_iff (r : Regex α) : isOne r = true ↔ r = .one := by
  cases r <;> simp [isOne]

theorem plus_inv {r s : Regex α} {w} :
    Matches (.plus r s) w → Matches r w ∨ Matches s w := by
  intro h
  cases h with
  | plusL h => exact .inl h
  | plusR h => exact .inr h

theorem cat_inv {r s : Regex α} {w} :
    Matches (.cat r s) w → ∃ w₁ w₂, w = w₁ ++ w₂ ∧ Matches r w₁ ∧ Matches s w₂ := by
  intro h
  cases h with
  | cat h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩

theorem plus_zero_left {s : Regex α} {w} : Matches (.plus .zero s) w ↔ Matches s w := by
  refine ⟨fun h => ?_, .plusR⟩
  cases h with
  | plusL h => cases h
  | plusR h => exact h

theorem plus_zero_right {r : Regex α} {w} : Matches (.plus r .zero) w ↔ Matches r w := by
  refine ⟨fun h => ?_, .plusL⟩
  cases h with
  | plusL h => exact h
  | plusR h => cases h

theorem cat_zero_left {s : Regex α} {w} :
    Matches (.cat .zero s) w ↔ Matches (.zero : Regex α) w := by
  refine ⟨fun h => ?_, fun h => by cases h⟩
  obtain ⟨_, _, _, h₁, _⟩ := cat_inv h
  cases h₁

theorem cat_zero_right {r : Regex α} {w} :
    Matches (.cat r .zero) w ↔ Matches (.zero : Regex α) w := by
  refine ⟨fun h => ?_, fun h => by cases h⟩
  obtain ⟨_, _, _, _, h₂⟩ := cat_inv h
  cases h₂

theorem cat_one_left {s : Regex α} {w} : Matches (.cat .one s) w ↔ Matches s w := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨w₁, w₂, hw, h₁, h₂⟩ := cat_inv h
    cases h₁
    rw [List.nil_append] at hw
    subst hw
    exact h₂
  · have step : Matches (.cat .one s) ([] ++ w) := .cat .one h
    simpa using step

theorem cat_one_right {r : Regex α} {w} : Matches (.cat r .one) w ↔ Matches r w := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨w₁, w₂, hw, h₁, h₂⟩ := cat_inv h
    cases h₂
    rw [List.append_nil] at hw
    subst hw
    exact h₁
  · have step : Matches (.cat r .one) (w ++ []) := .cat h .one
    simpa using step

theorem smartPlus_matches {r s : Regex α} {w} :
    Matches (smartPlus r s) w ↔ Matches (.plus r s) w := by
  unfold smartPlus
  by_cases hr : isZero r = true
  · rw [if_pos hr]
    obtain rfl := (isZero_iff r).mp hr
    exact plus_zero_left.symm
  · rw [if_neg hr]
    by_cases hs : isZero s = true
    · rw [if_pos hs]
      obtain rfl := (isZero_iff s).mp hs
      exact plus_zero_right.symm
    · rw [if_neg hs]

theorem smartCat_matches {r s : Regex α} {w} :
    Matches (smartCat r s) w ↔ Matches (.cat r s) w := by
  unfold smartCat
  by_cases hr : isZero r = true
  · rw [if_pos hr]
    obtain rfl := (isZero_iff r).mp hr
    exact cat_zero_left.symm
  · rw [if_neg hr]
    by_cases hs : isZero s = true
    · rw [if_pos hs]
      obtain rfl := (isZero_iff s).mp hs
      exact cat_zero_right.symm
    · rw [if_neg hs]
      by_cases h1r : isOne r = true
      · rw [if_pos h1r]
        obtain rfl := (isOne_iff r).mp h1r
        exact cat_one_left.symm
      · rw [if_neg h1r]
        by_cases h1s : isOne s = true
        · rw [if_pos h1s]
          obtain rfl := (isOne_iff s).mp h1s
          exact cat_one_right.symm
        · rw [if_neg h1s]

theorem null_iff_matches_nil : ∀ (r : Regex α), null r = true ↔ Matches r [] := by
  intro r
  induction r with
  | zero =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp [null] at h
      · cases h
  | one =>
      exact ⟨fun _ => .one, fun _ => rfl⟩
  | char a =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp [null] at h
      · cases h
  | plus r s ihr ihs =>
      simp only [null, Bool.or_eq_true]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases h with h | h
        · exact .plusL (ihr.mp h)
        · exact .plusR (ihs.mp h)
      · rcases plus_inv h with h | h
        · exact .inl (ihr.mpr h)
        · exact .inr (ihs.mpr h)
  | cat r s ihr ihs =>
      simp only [null, Bool.and_eq_true]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨hr, hs⟩ := h
        have step : Matches (.cat r s) ([] ++ []) := .cat (ihr.mp hr) (ihs.mp hs)
        simpa using step
      · obtain ⟨w₁, w₂, hw, h₁, h₂⟩ := cat_inv h
        have hw₁ : w₁ = [] := by
          cases w₁ with
          | nil => rfl
          | cons _ _ => simp at hw
        subst hw₁
        rw [List.nil_append] at hw
        subst hw
        exact ⟨ihr.mpr h₁, ihs.mpr h₂⟩
  | star r _ =>
      exact ⟨fun _ => .starNil, fun _ => rfl⟩

theorem deriv_correct [DecidableEq α] (r : Regex α) :
    ∀ (a : α) (w : List α), Matches (deriv a r) w ↔ Matches r (a :: w) := by
  induction r with
  | zero =>
      intro a w
      refine ⟨fun h => ?_, fun h => ?_⟩
      · cases h
      · cases h
  | one =>
      intro a w
      simp only [deriv]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · cases h
      · cases h
  | char b =>
      intro a w
      simp only [deriv]
      split
      next hab =>
        subst hab
        refine ⟨fun h => ?_, fun h => ?_⟩
        · cases h; exact .char a
        · cases h; exact .one
      next hab =>
        refine ⟨fun h => ?_, fun h => ?_⟩
        · cases h
        · cases h; exact absurd rfl hab
  | plus r s ihr ihs =>
      intro a w
      simp only [deriv]
      rw [smartPlus_matches]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases plus_inv h with h | h
        · exact .plusL ((ihr a w).mp h)
        · exact .plusR ((ihs a w).mp h)
      · rcases plus_inv h with h | h
        · exact .plusL ((ihr a w).mpr h)
        · exact .plusR ((ihs a w).mpr h)
  | cat r s ihr ihs =>
      intro a w
      simp only [deriv]
      by_cases hnull : null r = true
      · rw [if_pos hnull, smartPlus_matches]
        have hr_nil : Matches r [] := (null_iff_matches_nil r).mp hnull
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rcases plus_inv h with h | h
          · rw [smartCat_matches] at h
            obtain ⟨w₁, w₂, hw, h₁, h₂⟩ := cat_inv h
            subst hw
            have step : Matches (.cat r s) ((a :: w₁) ++ w₂) :=
              .cat ((ihr a w₁).mp h₁) h₂
            simpa using step
          · have step : Matches (.cat r s) ([] ++ (a :: w)) :=
              .cat hr_nil ((ihs a w).mp h)
            simpa using step
        · obtain ⟨u, v, hw, hu, hv⟩ := cat_inv h
          cases u with
          | nil =>
              rw [List.nil_append] at hw
              subst hw
              exact .plusR ((ihs a w).mpr hv)
          | cons u₀ u' =>
              rw [List.cons_append] at hw
              injection hw with ha hw'
              subst ha
              subst hw'
              apply Matches.plusL
              rw [smartCat_matches]
              exact .cat ((ihr a u').mpr hu) hv
      · rw [if_neg hnull, smartCat_matches]
        have hr_not_nil : ¬ Matches r [] :=
          fun h => hnull ((null_iff_matches_nil r).mpr h)
        refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨w₁, w₂, hw, h₁, h₂⟩ := cat_inv h
          subst hw
          have step : Matches (.cat r s) ((a :: w₁) ++ w₂) :=
            .cat ((ihr a w₁).mp h₁) h₂
          simpa using step
        · obtain ⟨u, v, hw, hu, hv⟩ := cat_inv h
          cases u with
          | nil =>
              rw [List.nil_append] at hw
              exact absurd hu hr_not_nil
          | cons u₀ u' =>
              rw [List.cons_append] at hw
              injection hw with ha hw'
              subst ha
              subst hw'
              exact .cat ((ihr a u').mpr hu) hv
  | star r ih =>
      intro a w
      simp only [deriv]
      rw [smartCat_matches]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨w₁, w₂, hw, h₁, h₂⟩ := cat_inv h
        subst hw
        exact .starCons ((ih a w₁).mp h₁) h₂
      · cases h with
        | starCons hu hv =>
            exact .cat ((ih _ _).mpr hu) hv

theorem match_correct [DecidableEq α] :
    ∀ (r : Regex α) (w : List α), match_ r w = true ↔ Matches r w := by
  intro r w
  induction w generalizing r with
  | nil => exact null_iff_matches_nil r
  | cons a w ih =>
      show match_ (deriv a r) w = true ↔ Matches r (a :: w)
      rw [ih (deriv a r), deriv_correct r a w]

instance decidableMatches [DecidableEq α] (r : Regex α) (w : List α) :
    Decidable (Matches r w) :=
  decidable_of_iff (match_ r w = true) (match_correct r w)

end Regex
end RegexMatcher
