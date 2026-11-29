import PL_Lean.PL01_Basics

section Exercises

/-

## Exercises

Replace each `sorry` with a definition or proof.

Try to solve each exercise before looking back at similar examples.

-/


/-

### Exercise: NOR

Define NOR using Boolean operators.  It should be true exactly when both inputs are false.
Then, prove that NOR enjoys commutativity.

Hint: negate an appropriate use of `||`.

-/

def norB (a b : Bool) : Bool :=
  !(a || b)

example : norB true true = false := by rfl
example : norB true false = false := by rfl
example : norB false true = false := by rfl
example : norB false false = true := by rfl

theorem nor_commutative (a b : Bool) : norB a b = norB b a := by
  cases a with
  | true => cases b with
    | true => rfl
    | false => rfl
  | false => cases b with
    | true => rfl
    | false => rfl
/-

### Exercise: Negation agrees with pattern matching

Prove the following theorem. Hint: split into the two cases for `b`, then use `rfl`.

-/

theorem negB_eq_negMatch : ∀ b : Bool, negB b = negMatch b := by
  intro b
  cases b with
  | true => rfl
  | false => rfl

/-

### Exercise: Conjunction agrees with pattern matching

Prove the following theorem.

-/

theorem andB_eq_andMatch : ∀ a b : Bool, andB a b = andMatch a b := by
  intros a b
  cases a with
  | true => cases b with
    | true => rfl
    | false => rfl
  | false => cases b with
    | true => rfl
    | false => rfl


/-

### Exercise: Associativity of AND

State and prove the associativity of conjunction: a && (b && c) = (a && b) && c
-/

theorem and_associative (a b c : Bool) : (a && (b && c)) = ((a && b) && c) := by
  cases a with
  | true => cases b with
    | true => cases c with
      | true => rfl
      | false => rfl
    | false => cases c with
      | true => rfl
      | false => rfl
  | false => cases b with
    | true => cases c with
      | true => rfl
      | false => rfl
    | false => cases c with
      | true => rfl
      | false => rfl


/-
Hint: mind the priority of the operators && and =.
You can put your mouse over them in the Infoview to see what operands Lean
automatically groups together in the absence of parentheses.
-/

/-

### Exercise: All three

Define a function that returns true exactly when all three arguments are true.
First use Boolean operators. Then try a conditional or pattern matching.
Finally, show that the two definitions are equivalent.
-/

def allThree (a b c : Bool) : Bool :=
  a && b && c

def allThreeConditional (a b c : Bool) : Bool :=
  if a then
    if b then c else false
  else false

example : allThree true true true = true := by rfl
example : allThree true false true = false := by rfl

example : allThreeConditional true true true = true := by rfl
example : allThreeConditional true false true = false := by rfl


def allThreeMatch (a b c : Bool) : Bool :=
  match (a, b, c) with
  | (true, true, true) => true
  | (_, _, _) => false

example : allThreeMatch true true true = true := by rfl
example : allThreeMatch true false true = false := by rfl


example (a b c : Bool) : allThree a b c = allThreeMatch a b c := by
  cases a with
  | true => cases b with
    | true => cases c with
      | true => rfl
      | false => rfl
    | false => cases c with
      | true => rfl
      | false => rfl
  | false => cases b with
    | true => cases c with
      | true => rfl
      | false => rfl
    | false => cases c with
      | true => rfl
      | false => rfl

/-

### Exercise: De Morgan's law

Here is a small theorem requiring all four Boolean cases.
It is the Boolean form of one of De Morgan's laws.

-/

theorem deMorgan_nand (a b : Bool) :  !(a && b) = ((!a) || (!b)) := by
  cases a with
  | true => cases b with
    | true => rfl
    | false => rfl
  | false => cases b with
    | true => rfl
    | false => rfl
/-

### Exercise: Multiplexer

Write a function of type:

mux2 : Bool → Bool → Bool → Bool

such that `mux2 s0 a b` equals to `a` if `s0` is true, otherwise it equals to `b`.

Try with different implementation styles, using:
* the built-in logical connectives `!`, `&&`, `||`;
* conditional expressions;
* pattern matching.

Then, write a function of type:

mux4 : Bool → Bool → Bool → Bool → Bool → Bool → Bool

such that `mux4 s1 s0 a0 a1 a2 a3` equals to `ai` if `s1 s0` is the binary encoding of `i`.

In the implementation of `mux4`, try to reuse `mux2`.

-/

def mux2B (s0 a b : Bool) : Bool :=
  (s0 && a) || (!s0 && b)

def mux2Conditional (s0 a b : Bool) : Bool :=
  if s0 then a else b

def mux2Match (s0 a b : Bool) : Bool :=
  match s0 with
  | true => a
  | false => b

def mux4 (s1 s0 a0 a1 a2 a3 : Bool) : Bool :=
  match (s1, s0) with
  | (true, true) => a3
  | (false, true) => a1
  | (true, false) => a2
  | (false, false) => a0

def mux4_using_mux2 (s1 s0 a0 a1 a2 a3 : Bool) : Bool :=
  mux2Conditional s1 (mux2Conditional s0 a3 a2) (mux2Conditional s0 a1 a0)


example : mux4 false false false true false true = false := rfl
example : mux4 false true false true false true = true   := rfl
example : mux4 true false false true false true = false  := rfl
example : mux4 true true false true false true = true    := rfl

example : mux4_using_mux2 false false false true false true = false := by rfl
example : mux4_using_mux2 false true false true false true = true   := by rfl
example : mux4_using_mux2 true false false true false true = false  := by rfl
example : mux4_using_mux2 true true false true false true = true    := by rfl


end Exercises
