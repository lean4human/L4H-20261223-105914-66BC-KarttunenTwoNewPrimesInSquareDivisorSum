import Target
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

private def divisorSum (n : ℕ) := n.divisors.sum id

private theorem newPrimeInMaximum {n r : ℕ} (hn : n ≠ 0) (rPrime : r.Prime)
    (rNew : ¬ r ∣ n) (rDvd : r ∣ divisorSum n) :
    r ∈ (karttunenDivisor n).primeFactors := by
  classical
  let S := (divisorSum n).divisors.filter fun d => d.Coprime n
  have sigmaPos : 0 < divisorSum n := by
    have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, hn⟩
    exact (Nat.pos_of_ne_zero hn).trans_le (Finset.single_le_sum (f := id)
      (fun _ _ => Nat.zero_le _) hmem)
  have oneIn : 1 ∈ S := Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨one_dvd _, sigmaPos.ne'⟩, Nat.coprime_one_left _⟩
  obtain ⟨d, dIn, hd⟩ := Finset.exists_mem_eq_sup S ⟨1,oneIn⟩ id
  change S.sup id = d at hd
  change karttunenDivisor n = d at hd
  rw [hd]
  obtain ⟨dSigma, dCoprime⟩ := Finset.mem_filter.mp dIn
  have dPos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors dSigma) sigmaPos
  refine Nat.mem_primeFactors.mpr ⟨rPrime, ?_, dPos.ne'⟩
  by_contra hrd
  have productDvd : r*d ∣ divisorSum n :=
    ((rPrime.coprime_iff_not_dvd.mpr hrd).mul_dvd_of_dvd_of_dvd rDvd
      (Nat.dvd_of_mem_divisors dSigma))
  have productIn : r*d ∈ S := Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨productDvd, sigmaPos.ne'⟩,
      Nat.Coprime.mul_left (rPrime.coprime_iff_not_dvd.mpr rNew) dCoprime⟩
  have hBound : r*d ≤ karttunenDivisor n := Finset.le_sup (f := id) productIn
  rw [hd] at hBound
  exact (not_lt_of_ge hBound) (by
    have := Nat.mul_lt_mul_of_pos_right rPrime.one_lt dPos
    simpa using this)

private theorem residueFactor (p : ℕ) (residue : p % 3 = 1) :
    ∃ t : ℕ, p^2+p+1 = 3*t ∧ t % 3 = 1 := by
  let u := p / 3
  have h : p = 3*u+1 := by
    have := Nat.mod_add_div p 3
    rw [residue] at this
    omega
  use 3*(u*u+u)+1
  constructor
  · rw [h]
    ring
  · omega

/-- If the quadratic factor occurs, its quotient by three contributes a second
new prime whenever all original prime factors lie between the least factor
and that quotient. -/
theorem quadratic_factor_yields_two (n p : ℕ) (hn : n ≠ 0)
    (hp : 7 ≤ p) (residue : p % 3 = 1)
    (hmin : ∀ r, r.Prime → r ∣ n → p ≤ r)
    (hmax : ∀ r, r.Prime → r ∣ n → 3*r < p^2+p+1)
    (hquad : p^2+p+1 ∣ divisorSum n) :
    2 ≤ (karttunenDivisor n).primeFactors.card := by
  obtain ⟨t, ht, tresidue⟩ := residueFactor p residue
  have tLarge : 2 ≤ t := by nlinarith
  have tSmall : t < p^2 := by nlinarith
  have hThree : ¬ (3 : ℕ) ∣ n := fun h => by
    have := hmin 3 (by decide) h
    omega
  let r := t.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have dvdT : r ∣ t := Nat.minFac_dvd t
  have rNew : ¬ r ∣ n := by
    intro old
    have hrge := hmin r hr old
    by_cases primeT : t.Prime
    · have hrT : r = t := (Nat.prime_dvd_prime_iff_eq hr primeT).mp dvdT
      have hmaxR := hmax r hr old
      omega
    · have small := Nat.minFac_sq_le_self (by omega : 0 < t) primeT
      change r^2 ≤ t at small
      have sqGe : p^2 ≤ r^2 := Nat.pow_le_pow_left hrge 2
      exact (Nat.not_le_of_lt tSmall) (sqGe.trans small)
  have distinct : (3 : ℕ) ≠ r := by
    intro e
    have dv : 3 ∣ t := e ▸ dvdT
    rw [Nat.dvd_iff_mod_eq_zero,tresidue] at dv
    omega
  have d3 : 3 ∣ divisorSum n := (show 3 ∣ p^2+p+1 from ⟨t,ht⟩).trans hquad
  have dr : r ∣ divisorSum n := dvdT.trans ((dvd_mul_left t 3).trans (ht ▸ hquad))
  have both : ({3,r} : Finset ℕ) ⊆ (karttunenDivisor n).primeFactors := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact newPrimeInMaximum hn (by decide) hThree d3
    · exact newPrimeInMaximum hn hr rNew dr
  simpa [Finset.card_insert_of_notMem, distinct] using Finset.card_le_card both


private theorem divides_every_three_block (p m : ℕ) :
    p^2+p+1 ∣ ∑ i ∈ Finset.range (3*m), p^i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add]
    apply dvd_add ih
    refine ⟨p^(3*m), ?_⟩
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_add, pow_zero]
    ring

/-- A divisor-sum length divisible by three supplies the quadratic factor. -/
theorem length_three_yields_two (n p : ℕ) (hn : n ≠ 0)
    (hp : 7 ≤ p) (residue : p % 3 = 1)
    (support : p ∈ n.primeFactors) (length : 3 ∣ n.factorization p + 1)
    (hmin : ∀ r, r.Prime → r ∣ n → p ≤ r)
    (hmax : ∀ r, r.Prime → r ∣ n → 3*r < p^2+p+1) :
    2 ≤ (karttunenDivisor n).primeFactors.card := by
  apply quadratic_factor_yields_two n p hn hp residue hmin hmax
  unfold divisorSum
  change p^2+p+1 ∣ ∑ i ∈ n.divisors, i
  rw [← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  have term : p^2+p+1 ∣ ∑ i ∈ Finset.range (n.factorization p + 1), p^(i*1) := by
    simp only [mul_one]
    obtain ⟨m, hm⟩ := length
    rw [hm]
    exact divides_every_three_block p m
  exact term.trans (Finset.dvd_prod_of_mem _ support)

private theorem example_support {r : ℕ} (prime : r.Prime)
    (dvd : r ∣ 7^2*11^4) : r = 7 ∨ r = 11 := by
  rcases prime.dvd_mul.mp dvd with h|h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 7)).mp
      (prime.dvd_of_dvd_pow h))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 11)).mp
      (prime.dvd_of_dvd_pow h))

theorem seven_eleven_example :
    2 ≤ (karttunenDivisor (7^2*11^4)).primeFactors.card := by
  have p7 : Nat.Prime 7 := by decide
  have p11 : Nat.Prime 11 := by decide
  have factor : (7^2*11^4 : ℕ).factorization 7 = 2 := by
    rw [Nat.factorization_mul (by decide) (by decide), p7.factorization_pow, p11.factorization_pow]
    simp
  have support : 7 ∈ (7^2*11^4 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨p7, by decide, by decide⟩
  apply length_three_yields_two (7^2*11^4) 7 (by decide) (by decide) (by decide) support
    (by rw [factor])
  · intro r prime dvd
    rcases example_support prime dvd with rfl|rfl <;> decide
  · intro r prime dvd
    rcases example_support prime dvd with rfl|rfl <;> decide

theorem example_new_primes :
    3 ∈ (karttunenDivisor (7^2*11^4)).primeFactors ∧
    19 ∈ (karttunenDivisor (7^2*11^4)).primeFactors := by
  have p7 : Nat.Prime 7 := by decide
  have p11 : Nat.Prime 11 := by decide
  have coprime : Nat.Coprime (7^2) (11^4) := by decide
  have sig : divisorSum (7^2 * 11^4) = 57 * 16105 := by
    change (∑ d ∈ (7^2*11^4 : ℕ).divisors, d) = _
    rw [← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime coprime,
      ArithmeticFunction.sigma_apply_prime_pow p7, ArithmeticFunction.sigma_apply_prime_pow p11]
    decide
  exact ⟨newPrimeInMaximum (by decide) (by decide) (by decide) (by rw [sig]; decide),
    newPrimeInMaximum (by decide) (by decide) (by decide) (by rw [sig]; decide)⟩

#print axioms quadratic_factor_yields_two
#print axioms length_three_yields_two
#print axioms seven_eleven_example
