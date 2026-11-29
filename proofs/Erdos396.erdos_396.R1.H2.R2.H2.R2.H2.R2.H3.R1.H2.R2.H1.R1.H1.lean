import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R1_H2_R2_H1_R1
import Mathlib
import Mathlib.NumberTheory.Chebyshev


/-! Verified one-prime and digit-box results of the Erdős 396 project. -/

-- Step Erdos396.erdos_396.R5.H1: hypothesis H1 of reduction Erdos396.erdos_396.R5
-- Credit: @Hankyone
-- Reused, with thanks: the Kummer remainder and digit criteria are from the merged proof of
-- Erdos396.erdos_396.R2.H2.R1.H1 by @DPS0340, and the congruence count is the lemma of the same
-- name in the merged reduction Erdos396.erdos_396.R2 by @ChristFollower873461.

open Finset

namespace OMA.E396R5H1

/-- Kummer, remainder form (from the proof of Erdos396.erdos_396.R2.H2.R1.H1 by @DPS0340). -/
theorem kummer_rem (n p j : ℕ) (hp : p.Prime) (hj1 : 1 ≤ j) (hrem : p ^ j ≤ 2 * (n % p ^ j)) :
    p ∣ n.centralBinom := by
  have hp1 : 1 < p := hp.one_lt
  have hmod_le : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
  have hpow_le : p ^ j ≤ n + n := by omega
  have hj_log : j ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp1 hpow_le
  have hmem : j ∈ (Ico 1 (Nat.log p (n + n) + 1)).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    rw [mem_filter, mem_Ico]
    exact ⟨⟨hj1, Nat.lt_succ_of_le hj_log⟩, by omega⟩
  have hcard_pos : 0 < ((Ico 1 (Nat.log p (n + n) + 1)).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i)).card :=
    Finset.card_pos.mpr ⟨j, hmem⟩
  have hfact_pos : 0 < n.centralBinom.factorization p := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
    exact hcard_pos
  by_contra hndvd
  have hzero : n.centralBinom.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hndvd
  omega

/-- Kummer, digit form (from the proof of Erdos396.erdos_396.R2.H2.R1.H1 by @DPS0340). -/
theorem kummer_digit (n p r : ℕ) (hp : p.Prime) (hdig : p ≤ 2 * ((n / p ^ r) % p)) :
    p ∣ n.centralBinom := by
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  have hpr1 : p ^ (r + 1) = p ^ r * p := pow_succ p r
  have hdiv_eq : (n / p ^ r) % p = (n % p ^ (r + 1)) / p ^ r := by
    have hlt : (n % p ^ (r + 1)) / p ^ r < p := by
      refine Nat.div_lt_of_lt_mul ?_
      rw [← hpr1]
      exact Nat.mod_lt n (pow_pos hp.pos (r + 1))
    have hsplit : n / p ^ r = (n % p ^ (r + 1)) / p ^ r + p * (n / p ^ (r + 1)) := by
      conv_lhs => rw [← Nat.div_add_mod n (p ^ (r + 1))]
      rw [hpr1, Nat.mul_assoc, Nat.add_comm,
        Nat.add_mul_div_left _ _ hpr_pos]
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hdiv_eq] at hdig
  have hmul : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    calc
      p ^ (r + 1) = p ^ r * p := hpr1
      _ ≤ p ^ r * (2 * ((n % p ^ (r + 1)) / p ^ r)) :=
        Nat.mul_le_mul_left (p ^ r) hdig
      _ = 2 * (p ^ r * ((n % p ^ (r + 1)) / p ^ r)) := by ring
      _ ≤ 2 * (n % p ^ (r + 1)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_div_le (n % p ^ (r + 1)) (p ^ r))
  exact kummer_rem n p (r + 1) hp (by omega) hmul

/-- One congruence can hit at most once in each full block of length `q` (from the merged
reduction Erdos396.erdos_396.R2 by @ChristFollower873461). -/
theorem congruence_count (M T q i : ℕ) (hq : q.Coprime M) :
    ((range T).filter (fun t => M * (t + 1) ≡ i [MOD q])).card ≤ T / q + 1 := by
  classical
  rw [← card_range (T / q + 1)]
  apply card_le_card_of_injOn (fun t => t / q)
  · intro t ht
    have ht' := mem_range.mp (mem_filter.mp ht).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro t ht u hu heq
    have he := ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm).cancel_left_of_coprime hq
    have hmod : t % q = u % q := Nat.ModEq.add_right_cancel' 1 he
    have ht' := Nat.mod_add_div t q
    have hu' := Nat.mod_add_div u q
    change t / q = u / q at heq
    rw [heq, hmod] at ht'
    omega

/-- Digits below position `R + 1` are not changed by reducing modulo `p ^ (R + 1)`. -/
lemma digit_mod (p c R r : ℕ) (hr : r ≤ R) :
    (c % p ^ (R + 1) / p ^ r) % p = (c / p ^ r) % p := by
  have hsplit : p ^ (R + 1) = p ^ r * p ^ (R + 1 - r) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

/-- The single-prime digit sieve. -/
theorem sieve_one (M T p R i : ℕ) (hp : p.Prime) (hpM : ¬ p ∣ M) (hi : i < p) (hiM : i < M) :
    ((range T).filter fun t =>
        p ∣ M * (t + 1) - 1 - i ∧ ¬ p ∣ (M * (t + 1) - 1).centralBinom).card ≤
      (T / p ^ (R + 1) + 1) *
        ((range (p ^ (R + 1))).filter fun c =>
          c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p).card := by
  have hcop : (p ^ (R + 1)).Coprime M :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpM)
  have hsub : ((range T).filter fun t =>
        p ∣ M * (t + 1) - 1 - i ∧ ¬ p ∣ (M * (t + 1) - 1).centralBinom) ⊆
      ((range (p ^ (R + 1))).filter fun c =>
          c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p).biUnion fun c =>
        (range T).filter fun t => M * (t + 1) ≡ c + 1 [MOD p ^ (R + 1)] := by
    intro t ht
    obtain ⟨htT, hdvd, hnd⟩ := mem_filter.mp ht
    have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
    have hn : M * (t + 1) - 1 + 1 = M * (t + 1) := by omega
    have hin : i ≤ M * (t + 1) - 1 := by omega
    refine mem_biUnion.mpr ⟨(M * (t + 1) - 1) % p ^ (R + 1),
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)), ?_, ?_⟩,
      mem_filter.mpr ⟨htT, ?_⟩⟩
    · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero R))]
      have h : i ≡ M * (t + 1) - 1 [MOD p] := (Nat.modEq_iff_dvd' hin).mpr hdvd
      have h' : i % p = (M * (t + 1) - 1) % p := h
      rw [← h', Nat.mod_eq_of_lt hi]
    · intro r hr
      rw [mem_range] at hr
      rw [digit_mod p _ R (r + 1) (by omega)]
      by_contra hge
      exact hnd (kummer_digit _ p (r + 1) hp (by omega))
    · have h := (Nat.mod_modEq (M * (t + 1) - 1) (p ^ (R + 1))).symm.add_right 1
      rw [hn] at h
      exact h
  calc ((range T).filter fun t =>
          p ∣ M * (t + 1) - 1 - i ∧ ¬ p ∣ (M * (t + 1) - 1).centralBinom).card
      ≤ (((range (p ^ (R + 1))).filter fun c =>
          c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p).biUnion fun c =>
        (range T).filter fun t => M * (t + 1) ≡ c + 1 [MOD p ^ (R + 1)]).card :=
        card_le_card hsub
    _ ≤ ∑ c ∈ (range (p ^ (R + 1))).filter fun c =>
          c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p,
          ((range T).filter fun t => M * (t + 1) ≡ c + 1 [MOD p ^ (R + 1)]).card :=
        card_biUnion_le
    _ ≤ ∑ _c ∈ (range (p ^ (R + 1))).filter fun c =>
          c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p, (T / p ^ (R + 1) + 1) :=
        sum_le_sum fun c _ => congruence_count M T _ (c + 1) hcop
    _ = (T / p ^ (R + 1) + 1) *
        ((range (p ^ (R + 1))).filter fun c =>
          c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p).card := by
        rw [sum_const, smul_eq_mul, mul_comm]

end OMA.E396R5H1



-- Step Erdos396.erdos_396.R5.H2: hypothesis H2 of reduction Erdos396.erdos_396.R5
-- Credit: @Hankyone

open Finset

namespace OMA.E396R5H2

/-- Digits below position `R + 1` are not changed by reducing modulo `p ^ (R + 1)`. -/
lemma digit_mod (p c R r : ℕ) (hr : r ≤ R) :
    (c % p ^ (R + 1) / p ^ r) % p = (c / p ^ r) % p := by
  have hsplit : p ^ (R + 1) = p ^ r * p ^ (R + 1 - r) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

/-- The digit box has at most `((p + 1) / 2) ^ R` elements: peel off the top digit. -/
theorem box_card (p i : ℕ) (hp : 0 < p) (R : ℕ) :
    ((range (p ^ (R + 1))).filter fun c =>
        c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p).card ≤ ((p + 1) / 2) ^ R := by
  induction R with
  | zero =>
    rw [pow_zero]
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha1, ha2, -⟩ := mem_filter.mp ha
    obtain ⟨hb1, hb2, -⟩ := mem_filter.mp hb
    rw [mem_range, zero_add, pow_one] at ha1 hb1
    rw [Nat.mod_eq_of_lt ha1] at ha2
    rw [Nat.mod_eq_of_lt hb1] at hb2
    omega
  | succ R ih =>
    have hq : 0 < p ^ (R + 1) := pow_pos hp _
    refine le_trans (card_le_card_of_injOn
      (t := ((range (p ^ (R + 1))).filter fun c =>
        c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p) ×ˢ
          range ((p + 1) / 2))
      (fun c => (c % p ^ (R + 1), c / p ^ (R + 1))) ?_ ?_) ?_
    · intro c hc
      obtain ⟨hc1, hc2, hc3⟩ := mem_filter.mp hc
      rw [mem_range] at hc1
      have hdlt : c / p ^ (R + 1) < p := by
        apply Nat.div_lt_of_lt_mul
        rw [← pow_succ]
        exact hc1
      have htop := hc3 R (mem_range.mpr (Nat.lt_succ_self R))
      rw [Nat.mod_eq_of_lt hdlt] at htop
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), ?_, ?_⟩,
        mem_range.mpr (show c / p ^ (R + 1) < (p + 1) / 2 by omega)⟩
      · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero R))]
        exact hc2
      · intro r hr
        rw [mem_range] at hr
        rw [digit_mod p c R (r + 1) (by omega)]
        exact hc3 r (mem_range.mpr (by omega))
    · intro a _ b _ hab
      have h1 : a % p ^ (R + 1) = b % p ^ (R + 1) := congrArg Prod.fst hab
      have h2 : a / p ^ (R + 1) = b / p ^ (R + 1) := congrArg Prod.snd hab
      rw [← Nat.mod_add_div a (p ^ (R + 1)), ← Nat.mod_add_div b (p ^ (R + 1)), h1, h2]
    · rw [card_product, card_range, pow_succ]
      exact Nat.mul_le_mul_right _ ih

end OMA.E396R5H2




/- A uniform reciprocal-prime bound on (2^a, 2^(2a)] for the carry sieve. -/

open Finset
namespace PrefixWitness

def primeBand (a b : ℕ) : Finset ℕ := (Nat.primesLE b).filter (fun p => a<p)
noncomputable def bandMass (a b : ℕ) : ℝ := ∑ p ∈ primeBand a b, 1/(p:ℝ)

theorem primeBand_mem {p a b : ℕ} : p ∈ primeBand a b ↔ p.Prime ∧ a<p ∧ p≤b := by
  simp only [primeBand,mem_filter,Nat.mem_primesLE]
  tauto

theorem splitBand {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c) :
    bandMass a c = bandMass a b + bandMass b c := by
  have u : primeBand a c = primeBand a b ∪ primeBand b c := by
    ext p
    simp only [mem_union,primeBand_mem]
    by_cases h : p≤b <;> grind
  have dis : Disjoint (primeBand a b) (primeBand b c) := by
    apply disjoint_left.mpr
    intro p l r
    exact (not_lt_of_ge (primeBand_mem.mp l).2.2) (primeBand_mem.mp r).2.1
  rw [bandMass,u,sum_union dis,bandMass,bandMass]

theorem dyadicPrimeMass {h : ℕ} (hh : 1 ≤ h) :
    bandMass (2^h) (2^(h+1)) ≤ 4/(h:ℝ) := by
  let t : ℕ := 2^h
  let S := primeBand t (2^(h+1))
  have tpos : (0:ℝ)<t := by dsimp [t]; positivity
  have hpos : (0:ℝ)<h := by exact_mod_cast hh
  have lg2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have logt : Real.log (t:ℝ) = h*Real.log 2 := by simp [t,Real.log_pow]
  have log4 : Real.log 4 = 2*Real.log 2 := by
    have eq := Real.log_pow (2:ℝ) 2
    norm_num at eq
    linarith
  have sumBound : bandMass t (2^(h+1)) ≤ (S.card:ℝ)/t := by
    unfold bandMass
    calc ∑ p ∈ S, 1/(p:ℝ) ≤ ∑ _p ∈ S, 1/(t:ℝ) := by
           apply sum_le_sum
           intro p hp
           exact one_div_le_one_div_of_le tpos (by exact_mod_cast (primeBand_mem.mp hp).2.1.le)
         _ = _ := by simp [div_eq_mul_inv]
  have weighted : (S.card:ℝ)*Real.log (t:ℝ) ≤ Real.log 4 * (2*t) := by
    calc (S.card:ℝ)*Real.log (t:ℝ) = ∑ _p ∈ S, Real.log (t:ℝ) := by simp
         _ ≤ ∑ p ∈ S, Real.log (p:ℝ) := by
           apply sum_le_sum
           intro p hp
           exact Real.log_le_log tpos (by exact_mod_cast (primeBand_mem.mp hp).2.1.le)
         _ ≤ ∑ p ∈ Nat.primesLE (2^(h+1)), Real.log (p:ℝ) := by
           apply sum_le_sum_of_subset_of_nonneg
           · intro p hp
             exact Nat.mem_primesLE.mpr ⟨(primeBand_mem.mp hp).2.2,(primeBand_mem.mp hp).1⟩
           · intro p hp _
             exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos)
         _ = Chebyshev.theta (2^(h+1):ℕ) := (Chebyshev.theta_eq_sum_primesLE_log _).symm
         _ ≤ _ := by
           have e := Chebyshev.theta_le_log4_mul_x (show (0:ℝ) ≤ ((2^(h+1):ℕ):ℝ) by positivity)
           simpa [t,pow_succ,mul_comm] using e
  rw [logt,log4] at weighted
  apply sumBound.trans
  apply (div_le_div_iff₀ tpos hpos).mpr
  exact le_of_mul_le_mul_right (show (S.card:ℝ)*h*Real.log 2 ≤ 4*t*Real.log 2 by
    nlinarith only [weighted]) lg2

theorem squareShell {a : ℕ} (ha : 0<a) : bandMass (2^a) (2^(2*a)) ≤ 4 := by
  have pos : 0 < (a:ℝ) := by exact_mod_cast ha
  have grow (j : ℕ) : bandMass (2^a) (2^(a+j)) ≤ (j:ℝ)*(4/(a:ℝ)) := by
    induction j with
    | zero =>
      have empty : primeBand (2^a) (2^a) = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun p h => (not_lt_of_ge (primeBand_mem.mp h).2.2) (primeBand_mem.mp h).2.1)
      simp [bandMass, empty]
    | succ j ih =>
      have h := splitBand (a:=2^a) (b:=2^(a+j)) (c:=2^(a+j+1))
        (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [show a+(j+1)=a+j+1 by omega,h]
      have step := dyadicPrimeMass (h:=a+j) (by omega)
      have ar : (a:ℝ) ≤ ((a+j:ℕ):ℝ) := by exact_mod_cast (Nat.le_add_right a j)
      have cost : 4 / ((a+j:ℕ):ℝ) ≤ 4 / (a:ℝ) := div_le_div_of_nonneg_left (by norm_num) pos ar
      push_cast
      linarith [ih, step.trans cost]
  have endBound := grow a
  rw [← two_mul] at endBound
  convert endBound using 1
  field_simp

end PrefixWitness

namespace PrefixWitness
open Finset

def noCarry (M T p i : ℕ) : Finset ℕ :=
  (range T).filter fun t => p ∣ M*(t+1)-1-i ∧ ¬p ∣ (M*(t+1)-1).centralBinom

/-- Keeping the reciprocal prime in the digit count permits uniform summation over square shells. -/
theorem onePrimeLoss {M T p R i : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (cop : ¬p∣M) (hi : i<p) (hM : i<M) (ht : p^(R+1)≤T) :
    ((noCarry M T p i).card : ℝ) ≤ (2*T)*(1/(p:ℝ))*(2/3:ℝ)^R := by
  have box := OMA.E396R5H1.sieve_one M T p R i hp cop hi hM
  have size := (Nat.mul_le_mul_left (T/p^(R+1)+1) (OMA.E396R5H2.box_card p i hp.pos R))
  have bound : (noCarry M T p i).card ≤ (T/p^(R+1)+1)*(((p+1)/2)^R) := box.trans size
  have pp : (0:ℝ)<p := by exact_mod_cast hp.pos
  have p3 : (3:ℝ)≤p := by exact_mod_cast hp3
  have powerPos : 0<(p:ℝ)^(R+1) := pow_pos pp _
  have copies : ((T/p^(R+1)+1:ℕ):ℝ) ≤ 2*T/(p:ℝ)^(R+1) := by
    have nle := Nat.div_mul_le_self T (p^(R+1))
    have top : (p:ℝ)^(R+1) ≤ T := by exact_mod_cast ht
    have div : ((T/p^(R+1):ℕ):ℝ)*(p:ℝ)^(R+1) ≤ T := by exact_mod_cast nle
    rw [div_eq_mul_inv] at *
    apply (le_div_iff₀ powerPos).mpr
    push_cast
    nlinarith only [div,top]
  have half : (((p+1)/2:ℕ):ℝ) ≤ (2/3:ℝ)*p := by
    have raw := Nat.div_mul_le_self (p+1) 2
    have r : (((p+1)/2:ℕ):ℝ)*2 ≤ (p:ℝ)+1 := by exact_mod_cast raw
    linarith
  have count : ((noCarry M T p i).card:ℝ) ≤ ((T/p^(R+1)+1:ℕ):ℝ)*(((p+1)/2:ℕ):ℝ)^R := by
    exact_mod_cast bound
  calc ((noCarry M T p i).card:ℝ) ≤ _ := count
       _ ≤ (2*T/(p:ℝ)^(R+1))*(((2/3:ℝ)*p)^R) :=
         mul_le_mul copies (pow_le_pow_left₀ (by positivity) half R) (by positivity) (by positivity)
       _ = (2*T)*(1/(p:ℝ))*(2/3:ℝ)^R := by rw [mul_pow,pow_succ]; field_simp

open Classical in
def failures (m a b T : ℕ) : Finset ℕ :=
  (range T).filter fun t => ∃ i < m, ∃ p ∈ primeBand a b, m<p ∧
    p ∣ m.factorial*(t+1)-1-i ∧ ¬p ∣ (m.factorial*(t+1)-1).centralBinom

theorem bandLoss {m a b T R : ℕ} (hm : 2 ≤ m) (hT : b^(R+1) ≤ T) :
    ((failures m a b T).card:ℝ) ≤ m*(2*T)*(2/3:ℝ)^R*bandMass a b := by
  classical
  let S := (primeBand a b).filter (fun p => m<p)
  let bad (i p : ℕ) := noCarry m.factorial T p i
  have sub : failures m a b T ⊆ (range m).biUnion (fun i => S.biUnion (bad i)) := by
    intro t h
    obtain ⟨ht,i,hi,p,hp,hm,hit,no⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨hp,hm⟩,mem_filter.mpr ⟨ht,hit,no⟩⟩⟩
  have size : (failures m a b T).card ≤ ∑ i ∈ range m, ∑ p ∈ S, (bad i p).card := by
    apply (card_le_card sub).trans
    exact card_biUnion_le.trans (sum_le_sum (fun i _ => card_biUnion_le))
  have primeMass : (∑ p ∈ S, 1/(p:ℝ)) ≤ bandMass a b :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  let c : ℝ := (2*T)*(2/3:ℝ)^R
  have cpos : 0 ≤ c := by dsimp [c]; positivity
  have each {i : ℕ} (hi : i < m) : (∑ p ∈ S, ((bad i p).card:ℝ)) ≤ c*bandMass a b := by
    calc ∑ p ∈ S, ((bad i p).card:ℝ) ≤ ∑ p ∈ S, c*(1/(p:ℝ)) := by
           apply sum_le_sum
           intro p hp
           obtain ⟨hb,hmp⟩ := mem_filter.mp hp
           obtain ⟨prime,_,top⟩ := primeBand_mem.mp hb
           have bound := onePrimeLoss (M:=m.factorial) (R:=R) prime (by omega)
             (fun d => (Nat.not_le_of_gt hmp) (prime.dvd_factorial.mp d)) (hi.trans hmp)
             (hi.trans_le (Nat.self_le_factorial m)) ((Nat.pow_le_pow_left top _).trans hT)
           simpa only [bad,c,mul_assoc,mul_left_comm,mul_comm] using bound
         _ = c*∑ p ∈ S, 1/(p:ℝ) := (mul_sum ..).symm
         _ ≤ _ := mul_le_mul_of_nonneg_left primeMass cpos
  calc ((failures m a b T).card:ℝ) ≤ ∑ i ∈ range m, ∑ p ∈ S, ((bad i p).card:ℝ) := by exact_mod_cast size
       _ ≤ ∑ _i ∈ range m, c*bandMass a b := sum_le_sum (fun i hi => each (mem_range.mp hi))
       _ = _ := by simp [c]; ring

end PrefixWitness

namespace PrefixWitness
open Finset

def shellTop (j : ℕ) : ℕ := 2^(2^j)
theorem shellStep (j : ℕ) : shellTop (j+1) = (shellTop j)^2 := by
  simp only [shellTop, pow_succ 2 j, ←pow_mul]

theorem shellPos (j : ℕ) : 0 < shellTop j := by unfold shellTop; positivity

theorem unionFailures {m a b c T : ℕ} :
    (failures m a c T).card ≤ (failures m a b T).card + (failures m b c T).card := by
  classical
  apply (card_le_card ?_).trans (card_union_le (failures m a b T) (failures m b c T))
  intro t h
  obtain ⟨ht,i,hi,p,hp,hmp,hits⟩ := mem_filter.mp h
  obtain ⟨prime,ha,hc⟩ := primeBand_mem.mp hp
  by_cases hb : p≤b
  · exact mem_union_left _ (mem_filter.mpr ⟨ht,i,hi,p,primeBand_mem.mpr ⟨prime,ha,hb⟩,hmp,hits⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨ht,i,hi,p,primeBand_mem.mpr ⟨prime,by omega,hc⟩,hmp,hits⟩)

theorem shellLoss {m r T : ℕ} (hm : 2 ≤ m) (j : ℕ) (hT : (shellTop (j+1))^(r+1) ≤ T) :
    ((failures m (shellTop j) (shellTop (j+1)) T).card : ℝ) ≤
      8*(m:ℝ)*T*(2/3:ℝ)^r := by
  have cost : bandMass (shellTop j) (shellTop (j+1)) ≤ 4 := by
    have bound := squareShell (a:=2^j) (by positivity)
    simpa only [shellTop, pow_succ 2 j, mul_comm (2^j) 2] using bound
  apply (bandLoss hm hT).trans
  calc (m:ℝ)*(2*T)*(2/3:ℝ)^r*bandMass (shellTop j) (shellTop (j+1))
        ≤ (m:ℝ)*(2*T)*(2/3:ℝ)^r*4 := mul_le_mul_of_nonneg_left cost (by positivity)
       _ = _ := by ring

theorem dyadicCutoff {m : ℕ} (hm : 2 ≤ m) (j r T : ℕ) (hr : 2 ≤ r)
    (hT : (shellTop j)^(r+1) ≤ T) :
    ((failures m 1 (shellTop j) T).card : ℝ) ≤ 16*(m:ℝ)*T*(2/3:ℝ)^r := by
  induction j generalizing r T with
  | zero =>
    have empty : failures m 1 (shellTop 0) T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t h
      obtain ⟨_,i,_,p,hp,hmp,_⟩ := mem_filter.mp h
      have top : p≤2 := (primeBand_mem.mp hp).2.2
      omega
    rw [empty,card_empty,Nat.cast_zero]
    positivity
  | succ j ih =>
    have ht' : (shellTop j)^(2*r+1) ≤ T := calc
      _ ≤ (shellTop j)^(2*(r+1)) := Nat.pow_le_pow_right (shellPos j) (by omega)
      _ = (shellTop (j+1))^(r+1) := by rw [shellStep,pow_mul]
      _ ≤ _ := hT
    have prev := ih (2*r) T (by omega) ht'
    have last := shellLoss hm j hT
    have split : ((failures m 1 (shellTop (j+1)) T).card:ℝ) ≤
      (failures m 1 (shellTop j) T).card + (failures m (shellTop j) (shellTop (j+1)) T).card := by
      exact_mod_cast (unionFailures (m:=m) (a:=1) (b:=shellTop j) (c:=shellTop (j+1)) (T:=T))
    let z : ℝ := (2/3:ℝ)^r
    have zpos : 0≤z := by dsimp [z]; positivity
    have half : z≤1/2 := (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤2/3)
      (by norm_num : (2/3:ℝ)≤1) hr).trans (by norm_num)
    have scaled := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right half zpos)
      (show 0≤16*(m:ℝ)*T by positivity)
    rw [mul_comm 2 r,pow_mul] at prev
    change _ ≤ 16*(m:ℝ)*T*z^2 at prev
    change _ ≤ 8*(m:ℝ)*T*z at last
    change _ ≤ 16*(m:ℝ)*T*z
    nlinarith only [prev,last,split,scaled]

theorem shellCover {b : ℕ} (hb : 2 ≤ b) : ∃ j, b ≤ shellTop j ∧ shellTop j ≤ b^2 := by
  have ex : ∃ j, b ≤ shellTop j := by
    refine ⟨b,?_⟩
    have e := Nat.lt_pow_self (by decide : 1 < 2) (n:=b)
    have f := Nat.lt_pow_self (by decide : 1 < 2) (n:=2^b)
    exact (e.trans f).le
  let j := Nat.find ex
  have h := Nat.find_spec ex
  refine ⟨j,h,?_⟩
  cases hj : j with
  | zero => change 2 ≤ b^2; nlinarith
  | succ i =>
    have before : i < Nat.find ex := by change i<j; omega
    have small : shellTop i < b := by simpa using Nat.find_min ex before
    rw [shellStep]
    exact Nat.pow_le_pow_left small.le _

/-- For each fixed digit depth r, all primes up to a fixed power of the search limit
can be discarded at exponentially small cost in r. -/
theorem powerCutoff {m b r T : ℕ} (hm : 2 ≤ m) (hb : 2 ≤ b) (hr : 2 ≤ r)
    (limit : b^(2*(r+1)) ≤ T) :
    ((failures m 1 b T).card : ℝ) ≤ 16*(m:ℝ)*T*(2/3:ℝ)^r := by
  obtain ⟨j,cover,bound⟩ := shellCover hb
  have top : (shellTop j)^(r+1) ≤ T := calc
    _ ≤ (b^2)^(r+1) := Nat.pow_le_pow_left bound _
    _ = b^(2*(r+1)) := (pow_mul ..).symm
    _ ≤ _ := limit
  have inclusion : failures m 1 b T ⊆ failures m 1 (shellTop j) T := by
    intro t ht
    obtain ⟨hrange,i,hi,p,hp,tests⟩ := mem_filter.mp ht
    obtain ⟨prime,lo,high⟩ := primeBand_mem.mp hp
    exact mem_filter.mpr ⟨hrange,i,hi,p,primeBand_mem.mpr ⟨prime,lo,high.trans cover⟩,tests⟩
  exact (show ((failures m 1 b T).card:ℝ) ≤ (failures m 1 (shellTop j) T).card by
    exact_mod_cast card_le_card inclusion).trans (dyadicCutoff hm j r T hr top)

end PrefixWitness

-- Credit: @novnski
open Finset in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R1_H2_R2_H1_R1.H1 := by
  intro m b r T hm hb hr ht
  let A := (range T).filter fun t =>
    let n := m.factorial*(t+1)-1
    ∃ i < m, ∃ p : ℕ, p.Prime ∧ m < p ∧ p≤b ∧ p∣n-i ∧ ¬p∣n.centralBinom
  have eq : A = PrefixWitness.failures m 1 b T := by
    ext t
    simp only [A,PrefixWitness.failures,mem_filter,PrefixWitness.primeBand_mem]
    constructor
    · rintro ⟨inside,i,hi,p,hp,more,top,hit,fail⟩
      exact ⟨inside,i,hi,p,⟨hp,hp.one_lt,top⟩,more,hit,fail⟩
    · rintro ⟨inside,i,hi,p,⟨hp,_,top⟩,more,hit,fail⟩
      exact ⟨inside,i,hi,p,hp,more,top,hit,fail⟩
  change (A.card:ℝ) ≤ _
  rw [eq]
  exact PrefixWitness.powerCutoff hm hb hr ht
