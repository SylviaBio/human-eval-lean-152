module

/-! ## Implementation -/

public section

/--
Compares two arrays of match scores and guesses, returning an array where each entry
is `0` if the guess was correct and the absolute difference between the guess and the score
otherwise.
-/
def compareGuesses (game guess : Array Int) : Array Nat :=
  Array.zipWith (fun x y => (x - y).natAbs) game guess

/-! ## Tests -/

example : compareGuesses #[1, 2, 3, 4, 5, 1] #[1, 2, 3, 4, 2, -2] = #[0, 0, 0, 0, 3, 3] := by
  native_decide
example : compareGuesses #[0, 5, 0, 0, 0, 4] #[4, 1, 1, 0, 0, -2] = #[4, 4, 1, 0, 0, 6] := by
  native_decide
example : compareGuesses #[0, 0, 0, 0, 0, 0] #[0, 0, 0, 0, 0, 0] = #[0, 0, 0, 0, 0, 0] := by
  native_decide
example : compareGuesses #[1, 2, 3] #[-1, -2, -3] = #[2, 4, 6] := by native_decide
example : compareGuesses #[1, 2, 3, 5] #[-1, 2, 3, 4] = #[2, 0, 0, 1] := by native_decide

/-! ## Verification -/

@[simp, grind =]
theorem size_compareGuesses {game guess : Array Int} :
    (compareGuesses game guess).size = min game.size guess.size := by
  simp [compareGuesses]

theorem size_compareGuesses_of_size_eq {game guess : Array Int} (h : game.size = guess.size) :
    (compareGuesses game guess).size = game.size := by
  simp [h]

@[simp, grind =]
theorem getElem_compareGuesses {game guess : Array Int} {i : Nat}
    (hi : i < (compareGuesses game guess).size) :
    (compareGuesses game guess)[i] = (game[i]'(by grind) - guess[i]'(by grind)).natAbs := by
  simp [compareGuesses]

theorem getElem_compareGuesses_eq_zero_iff {game guess : Array Int} {i : Nat}
    (hi : i < (compareGuesses game guess).size) :
    (compareGuesses game guess)[i] = 0 ↔ game[i]'(by grind) = guess[i]'(by grind) := by
  simp only [getElem_compareGuesses]
  omega

theorem getElem_compareGuesses_eq_if {game guess : Array Int} {i : Nat}
    (hi : i < (compareGuesses game guess).size) :
    (compareGuesses game guess)[i] =
      if game[i]'(by grind) = guess[i]'(by grind) then
        0
      else
        (guess[i]'(by grind) - game[i]'(by grind)).natAbs := by
  simp only [getElem_compareGuesses]
  split <;> omega

theorem compareGuesses_comm {game guess : Array Int} :
    compareGuesses game guess = compareGuesses guess game := by
  apply Array.ext
  · simp [Nat.min_comm]
  · intro i h₁ h₂
    simp only [getElem_compareGuesses]
    omega

theorem compareGuesses_self {game : Array Int} :
    compareGuesses game game = Array.replicate game.size 0 := by
  apply Array.ext
  · simp
  · intro i h₁ h₂
    simp only [getElem_compareGuesses, Array.getElem_replicate]
    omega

/-!
## Prompt

```python3

def compare(game,guess):
    """I think we all remember that feeling when the result of some long-awaited
    event is finally known. The feelings and thoughts you have at that moment are
    definitely worth noting down and comparing.
    Your task is to determine if a person correctly guessed the results of a number of matches.
    You are given two arrays of scores and guesses of equal length, where each index shows a match. 
    Return an array of the same length denoting how far off each guess was. If they have guessed correctly,
    the value is 0, and if not, the value is the absolute difference between the guess and the score.
    
    
    example:

    compare([1,2,3,4,5,1],[1,2,3,4,2,-2]) -> [0,0,0,0,3,3]
    compare([0,5,0,0,0,4],[4,1,1,0,0,-2]) -> [4,4,1,0,0,6]
    """
```

## Canonical solution

```python3
    return [abs(x-y) for x,y in zip(game,guess)]
```

## Tests

```python3
def check(candidate):

    # Check some simple cases
    assert candidate([1,2,3,4,5,1],[1,2,3,4,2,-2])==[0,0,0,0,3,3], "This prints if this assert fails 1 (good for debugging!)"
    assert candidate([0,0,0,0,0,0],[0,0,0,0,0,0])==[0,0,0,0,0,0], "This prints if this assert fails 1 (good for debugging!)"
    assert candidate([1,2,3],[-1,-2,-3])==[2,4,6], "This prints if this assert fails 1 (good for debugging!)"
    assert candidate([1,2,3,5],[-1,2,3,4])==[2,0,0,1], "This prints if this assert fails 1 (good for debugging!)"

    # Check some edge cases that are easy to work out by hand.
    assert True, "This prints if this assert fails 2 (also good for debugging!)"

```
-/