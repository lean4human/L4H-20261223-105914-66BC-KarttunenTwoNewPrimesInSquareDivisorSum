import Std

namespace KarttunenExample

def candidate : Nat := 5 ^ 26 * 7 ^ 2

def divisorSum : Nat := ((5 ^ 27 - 1) / 4) * (1 + 7 + 7 ^ 2)

def primeCheck (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Fin p, 2 ≤ d.val → p % d.val ≠ 0

theorem outsidePrimeChecks :
    primeCheck 19 ∧ primeCheck 109 ∧ (19 : Nat) ≠ 109 := by
  unfold primeCheck
  decide

theorem outsideDivisors :
    19 ∣ divisorSum ∧ 109 ∣ divisorSum ∧
      Nat.gcd 19 candidate = 1 ∧ Nat.gcd 109 candidate = 1 := by decide

theorem orderChecks :
    5 ^ 9 % 19 = 1 ∧ 5 ^ 3 % 19 = 11 ∧
      5 ^ 27 % 109 = 1 ∧ 5 ^ 9 % 109 = 63 := by decide

#print axioms outsidePrimeChecks
#print axioms outsideDivisors
#print axioms orderChecks

end KarttunenExample
