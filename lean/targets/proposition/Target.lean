import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Divisors

def karttunenBlock (n : ℕ) : Prop :=
  0 < n ∧ 2 ≤ n.primeFactors.card ∧
    ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ∀ r : ℕ,
      r.Prime → p < r → r < q → r ∈ n.primeFactors

def karttunenSquare (n : ℕ) : Prop :=
  karttunenBlock n ∧ ∃ m : ℕ, n = m ^ 2

def karttunenDivisor (n : ℕ) : ℕ :=
  let sigma := n.divisors.sum id
  (sigma.divisors.filter (fun d => Nat.Coprime d n)).sup id

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, karttunenSquare n → 2 ≤ (karttunenDivisor n).primeFactors.card
