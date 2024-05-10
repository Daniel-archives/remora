import Regex
open RegexMatcher Regex

def a : Regex Char := .char 'a'
def b : Regex Char := .char 'b'
def ab : Regex Char := .cat a b
def aStar : Regex Char := .star a
def abOrBa : Regex Char := .plus (.cat a b) (.cat b a)
def aOpt : Regex Char := .plus .one a
def complex : Regex Char := .cat (.star aOpt) b

#guard match_ ab "ab".toList = true
#guard match_ ab "ba".toList = false
#guard match_ ab "".toList = false
#guard match_ aStar "".toList = true
#guard match_ aStar "aaaa".toList = true
#guard match_ aStar "aab".toList = false
#guard match_ abOrBa "ab".toList = true
#guard match_ abOrBa "ba".toList = true
#guard match_ abOrBa "aa".toList = false
#guard match_ complex "b".toList = true
#guard match_ complex "aaab".toList = true
#guard match_ complex "aaa".toList = false

example : Matches ab ['a', 'b'] := by decide
example : ¬ Matches ab ['b', 'a'] := by decide
example : Matches aStar [] := by decide
example : Matches aStar ['a', 'a', 'a'] := by decide
example : Matches complex ['a', 'a', 'b'] := by decide
