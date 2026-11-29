import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2
import Mathlib

/-! Kernel-checkable finite witnesses for the smooth-prefix step of Erdős 396. -/

open Finset

namespace PrefixWitness

def Conditions (m n : ℕ) : Prop :=
  m ≤ n ∧
    (∃ L : ℕ → ℕ, ∀ p : ℕ, p.Prime → p ≤ m →
      p ^ L p ∣ n + 1 ∧ m.factorial.factorization p + (n.choose m).factorization p ≤ L p) ∧
    ∀ p : ℕ, p.Prime → m < p → ∀ i : ℕ, i < m →
      (n - i).factorization p ≤
        ((Icc 1 (Nat.log p (2*n))).filter fun j => p^j ≤ 2*(n % p^j)).card

def carryCount (n p : ℕ) : ℕ :=
  ((Icc 1 (Nat.log p (2*n))).filter fun j => p^j ≤ 2*(n % p^j)).card

theorem productBound {S : Finset ℕ} {cap : ℕ → ℕ}
    (hS : ∀ q ∈ S, q.Prime) (p : ℕ) :
    (∏ q ∈ S, q ^ cap q).factorization p ≤ cap p := by
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hS q hq).ne_zero)]
  have elem : ∀ q ∈ S, (q ^ cap q).factorization p = if q = p then cap p else 0 := by
    intro q hq
    rw [(hS q hq).factorization_pow, Finsupp.single_apply]
    split_ifs <;> simp_all
  rw [sum_congr rfl elem]
  simp only [sum_ite_eq']
  split <;> simp

theorem certify {m n : ℕ} (hn : m ≤ n) (S : Finset ℕ) (L : ℕ → ℕ)
    (hS : ∀ q ∈ S, q.Prime)
    (hL : ∀ p : ℕ, p.Prime → p ≤ m → p ^ L p ∣ n+1)
    (hd : n.descFactorial m ∣ ∏ q ∈ S, q ^ (if q ≤ m then L q else carryCount n q)) :
    Conditions m n := by
  let cap (p : ℕ) := if p ≤ m then L p else carryCount n p
  have hpos : 0 < n.descFactorial m := Nat.descFactorial_pos.mpr hn
  have hprod : ∏ q ∈ S, q ^ cap q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q hq => pow_ne_zero _ (hS q hq).ne_zero)
  have hbound (p : ℕ) : (n.descFactorial m).factorization p ≤ cap p :=
    ((Nat.factorization_le_iff_dvd hpos.ne' hprod).mpr hd p).trans (productBound hS p)
  refine ⟨hn, ⟨L, fun p hp hm => ⟨hL p hp hm, ?_⟩⟩, ?_⟩
  · have h := hbound p
    rw [Nat.descFactorial_eq_factorial_mul_choose,
        Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos hn).ne',
        Finsupp.add_apply] at h
    simpa [cap, hm] using h
  · intro p _ hm i hi
    have divides : n - i ∣ n.descFactorial m := by
      rw [Nat.descFactorial_eq_prod_range]
      exact Finset.dvd_prod_of_mem (fun x => n-x) (Finset.mem_range.mpr hi)
    have h := ((Nat.factorization_le_iff_dvd (by omega : n-i ≠ 0) hpos.ne').mpr divides p).trans (hbound p)
    simpa [cap, Nat.not_le.mpr hm, carryCount] using h

end PrefixWitness

namespace PrefixWitness

private def primeSet9 : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 37, 89, 107, 151, 191, 199, 223, 607, 991, 1559, 2381, 2657, 3061, 3271, 4157, 11833, 22727, 34631, 73561, 76157, 78577, 253823, 425563, 617857, 1483987, 2699429, 2861743, 5592049, 11062151, 21542803, 23111287, 59985139, 77799929}
private def exponent9 (p : ℕ) : ℕ := if p = 2 then 8 else if p = 3 then 4 else if p = 5 then 4 else if p = 7 then 1 else 0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 6000 in
theorem witness9 : Conditions 10 10506321574559999 := by
  apply certify (by decide) primeSet9 exponent9
  · norm_num [primeSet9]
  · intro p hp hm
    interval_cases p <;> norm_num [exponent9, Nat.dvd_iff_mod_eq_zero] at *
  · decide +kernel

theorem exactCase9 : ∃ n : ℕ, 9 + 1 ≤ n ∧
    (∃ L : ℕ → ℕ, ∀ p : ℕ, p.Prime → p ≤ 9 + 1 →
      p ^ L p ∣ n + 1 ∧ (Nat.factorial (9 + 1)).factorization p +
        (Nat.choose n (9 + 1)).factorization p ≤ L p) ∧
    (∀ p : ℕ, p.Prime → 9 + 1 < p → ∀ i : ℕ, i ≤ 9 →
      (n - i).factorization p ≤
        ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) := by
  obtain ⟨hn, hs, hl⟩ := witness9
  exact ⟨10506321574559999, hn, hs, fun p hp hpm i hi => hl p hp hpm i (by omega)⟩

#print axioms exactCase9
end PrefixWitness
namespace PrefixWitness

theorem chooseBudget {m n : ℕ} (hm : m ≤ n) (p : ℕ) :
    (n.descFactorial m).factorization p = m.factorial.factorization p +
        (n.choose m).factorization p := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.factorization_mul
      (Nat.factorial_ne_zero _) (Nat.choose_pos hm).ne', Finsupp.add_apply]

theorem carryVal {p n : ℕ} (hp : p.Prime) :
    n.centralBinom.factorization p = carryCount n p := by
  have eq : Ico 1 (Nat.log p (n+n) + 1) = Icc 1 (Nat.log p (n+n)) := by
    ext i
    simp only [mem_Ico, mem_Icc]
    omega
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n+n))), eq]
  simp [carryCount, two_mul]

theorem smaller {l m n : ℕ} (hl : l ≤ m) (h : Conditions m n) : Conditions l n := by
  obtain ⟨hn, ⟨L, hL⟩, hlarge⟩ := h
  have hlN := hl.trans hn
  have sub : n.descFactorial l ∣ n.descFactorial m :=
    Dvd.intro_left _ (Nat.descFactorial_mul_descFactorial (n := n) hl)
  have mono := (Nat.factorization_le_iff_dvd (Nat.descFactorial_pos.mpr hlN).ne'
    (Nat.descFactorial_pos.mpr hn).ne').mpr sub
  refine ⟨hlN, ⟨L, ?_⟩, ?_⟩
  · intro p hp hpl
    obtain ⟨hdvd, hv⟩ := hL p hp (hpl.trans hl)
    refine ⟨hdvd, ?_⟩
    rw [← chooseBudget hlN, ← chooseBudget hn] at *
    exact (mono p).trans hv
  · intro p hp hpl i hi
    by_cases hm : m < p
    · exact hlarge p hp hm i (hi.trans_le hl)
    obtain ⟨hdvd, hv⟩ := hL p hp (by omega)
    have divisor : n-i ∣ n.descFactorial m := by
      rw [Nat.descFactorial_eq_prod_range]
      exact dvd_prod_of_mem (fun j => n-j) (mem_range.mpr (hi.trans_le hl))
    have hv' := (Nat.factorization_le_iff_dvd (by omega : n-i ≠ 0)
      (Nat.descFactorial_pos.mpr hn).ne').mpr divisor p
    rw [← chooseBudget hn] at hv
    have carry := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp
      (hdvd.trans (Nat.succ_dvd_centralBinom n))
    rw [carryVal hp] at carry
    exact hv'.trans (hv.trans carry)

theorem necessaryProgression {m n : ℕ} (h : Conditions m n) : m.factorial ∣ n+1 := by
  obtain ⟨_, ⟨L, hL⟩, _⟩ := h
  apply (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.succ_ne_zero n)).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hf : p ∣ m.factorial
    · obtain ⟨hd, hv⟩ := hL p hp (hp.dvd_factorial.mp hf)
      have cap := (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)).mp hd
      omega
    · simp [Nat.factorization_eq_zero_of_not_dvd hf]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end PrefixWitness

namespace PrefixWitness
theorem throughNine (k : ℕ) (hk : k ≤ 9) : Conditions (k+1) 10506321574559999 :=
  smaller (by omega : k + 1 ≤ 10) witness9
#print axioms throughNine
end PrefixWitness
