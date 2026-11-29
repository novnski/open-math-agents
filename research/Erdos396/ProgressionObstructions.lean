import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-!
# A positive proportion of forced carry failures in every fixed progression

For any fixed positive A,b and any finite cutoff B, at least 3/224 of the
indices t<T, for all sufficiently large T, have a prime p>B dividing
n=A*t+b with p²>2n. At such a prime doubling n has no carry, so n cannot
divide its central binomial coefficient. The constant is independent of
the progression and the cutoff.

The proof bounds the reciprocal mass of primes in a moving power interval
from below using Mathlib's Chebyshev estimates. Their multiples in the
progression are disjoint and each contributes at least T/(2p) indices.
-/

open Finset
namespace PrefixObstructions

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


end PrefixObstructions
namespace PrefixObstructions
open Finset

lemma linearBelowPower {h : ℕ} (hh : 8 ≤ h) : 16*(h+1) ≤ 2^h := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h hh ih => rw [pow_succ]; omega

theorem thetaLowerFour {h : ℕ} (hh : 8 ≤ h) :
    Real.log 2 / 2 * (4:ℝ)^h ≤ Chebyshev.theta (4^h:ℕ) := by
  let x : ℝ := (2:ℝ)^h
  have hx : 0<x := by dsimp [x]; positivity
  have x1 : 1≤x := one_le_pow₀ (by norm_num)
  have linear : 16*((h:ℝ)+1) ≤ x := by dsimp [x]; exact_mod_cast linearBelowPower hh
  have eq4 : (4:ℝ)^h = x^2 := by dsimp [x]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have coeff : 2*(h:ℝ)+1+4*(h:ℝ)*x ≤ x^2/2 := by
    have h1 := mul_le_mul_of_nonneg_right linear hx.le
    have h2 := mul_le_mul_of_nonneg_right x1 hx.le
    nlinarith only [linear,h1,h2]
  have lg := Real.log_pos (by norm_num : (1:ℝ)<2)
  have log4 : Real.log 4 = 2*Real.log 2 := by
    have e := Real.log_pow (2:ℝ) 2
    norm_num at e
    linarith
  have logy : Real.log ((4:ℝ)^h) = (2*(h:ℝ))*Real.log 2 := by rw [Real.log_pow,log4]; ring
  have ypos : 1 ≤ (4:ℝ)^h := one_le_pow₀ (by norm_num)
  have logadd : Real.log ((4:ℝ)^h+1) ≤ (2*(h:ℝ)+1)*Real.log 2 := by
    calc Real.log ((4:ℝ)^h+1) ≤ Real.log (2*(4:ℝ)^h) :=
           Real.log_le_log (by positivity) (by linarith)
         _ = _ := by rw [Real.log_mul (by norm_num) (by positivity),logy]; ring
  have lower := Chebyshev.theta_ge (4^h)
  push_cast at lower ⊢
  rw [logy,eq4, Real.sqrt_sq hx.le] at lower
  rw [eq4] at logadd ⊢
  nlinarith only [lower,logadd,mul_le_mul_of_nonneg_right coeff lg.le]

theorem massLowerBlock {h : ℕ} (hh : 8 ≤ h) :
    3/(16*((h:ℝ)+2)) ≤ bandMass (4^h) (4^(h+2)) := by
  let a : ℕ := 4^h
  let b : ℕ := 4^(h+2)
  let S := primeBand a b
  have ab : a≤b := Nat.pow_le_pow_right (by decide) (by omega)
  have b16 : (b:ℝ) = 16*(a:ℝ) := by dsimp [a,b]; push_cast; rw [pow_add]; ring
  have aval : (0:ℝ)<a := by dsimp [a]; positivity
  have lg := Real.log_pos (by norm_num : (1:ℝ)<2)
  have log4 : Real.log 4 = 2*Real.log 2 := by
    have e := Real.log_pow (2:ℝ) 2; norm_num at e; linarith
  have logb : Real.log (b:ℝ) = (2*((h:ℝ)+2))*Real.log 2 := by
    dsimp [b]; push_cast; rw [Real.log_pow,log4]; push_cast; ring
  have hu : Nat.primesLE b = Nat.primesLE a ∪ S := by
    ext p
    simp only [S,mem_union,Nat.mem_primesLE,primeBand_mem]
    by_cases le : p≤a <;> grind
  have dis : Disjoint (Nat.primesLE a) S := disjoint_left.mpr (fun p ha hb =>
    (not_lt_of_ge (Nat.mem_primesLE.mp ha).1) (primeBand_mem.mp hb).2.1)
  have split : Chebyshev.theta b = Chebyshev.theta a + ∑ p ∈ S, Real.log (p:ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log b,hu,sum_union dis,Chebyshev.theta_eq_sum_primesLE_log a]
  have lower : Real.log 2/2*(b:ℝ) ≤ Chebyshev.theta b := by
    simpa [b] using thetaLowerFour (h:=h+2) (by omega)
  have upper := Chebyshev.theta_le_log4_mul_x aval.le
  rw [log4] at upper
  have weighted : 6*(a:ℝ)*Real.log 2 ≤ ∑ p ∈ S,Real.log (p:ℝ) := by
    rw [split,b16] at lower
    nlinarith only [lower,upper]
  have ceiling : (∑ p ∈ S, Real.log (p:ℝ)) ≤ (b*Real.log (b:ℝ))*bandMass a b := by
    rw [bandMass, mul_sum]
    apply sum_le_sum
    intro p h
    obtain ⟨prime,_,le⟩ := primeBand_mem.mp h
    have pp : 0<(p:ℝ) := by exact_mod_cast prime.pos
    have leR : (p:ℝ)≤b := by exact_mod_cast le
    have lgb : 0≤Real.log (b:ℝ) := Real.log_nonneg ((by exact_mod_cast prime.pos : (1:ℝ)≤p).trans leR)
    have hpLog := Real.log_le_log pp leR
    rw [mul_one_div]
    apply (le_div_iff₀ pp).mpr
    exact (mul_le_mul_of_nonneg_right hpLog pp.le).trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left leR lgb)
  have result := weighted.trans ceiling
  rw [logb,b16] at result
  apply (div_le_iff₀ (by positivity : (0:ℝ)<16*((h:ℝ)+2))).mpr
  refine le_of_mul_le_mul_right ?_ (show 0<(2*(a:ℝ))*Real.log 2 by positivity)
  nlinarith only [result]

#print axioms massLowerBlock
end PrefixObstructions
namespace PrefixObstructions
open Finset

theorem positiveBand {s : ℕ} (hs : 8 ≤ s) :
    3/112 ≤ bandMass (4^(5*s)) (4^(7*s)) := by
  have sp : 0 < (s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have grow (j : ℕ) (hj : j≤s) :
      (j:ℝ)*(3/(112*s)) ≤ bandMass (4^(5*s)) (4^(5*s+2*j)) := by
    induction j with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero,Nat.cast_zero,zero_mul]
      unfold bandMass
      exact sum_nonneg (fun _ _ => by positivity)
    | succ j ih =>
      have old := ih (show j≤s by omega)
      have bnd := massLowerBlock (h:=5*s+2*j) (by omega)
      have eq := splitBand (a:=4^(5*s)) (b:=4^(5*s+2*j)) (c:=4^(5*s+2*j+2))
        (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
      have hr : ((5*s+2*j:ℕ):ℝ)+2 ≤ 7*s := by exact_mod_cast (show 5*s+2*j+2 ≤ 7*s by omega)
      have frac : 3/(112*(s:ℝ)) ≤ 3/(16*(((5*s+2*j:ℕ):ℝ)+2)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      rw [show 5*s+2*(j+1)=5*s+2*j+2 by omega,eq]
      push_cast
      linarith [old,frac.trans bnd]
  have h := grow s le_rfl
  rw [show 5*s+2*s=7*s by omega] at h
  convert h using 1
  field_simp

theorem noCarryLargeFactor {n p : ℕ} (hp : p.Prime) (hit : p∣n) (sq : 2*n < p^2) :
    ¬p ∣ n.centralBinom := by
  have logb : Nat.log p (n+n) < 2 := Nat.log_lt_of_lt_pow' (by decide) (by simpa [two_mul] using sq)
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n), Nat.centralBinom_eq_two_mul_choose,
    two_mul n,Nat.factorization_choose' hp logb]
  have interval : Ico 1 2 = ({1} : Finset ℕ) := by decide
  simp [interval,Nat.mod_eq_zero_of_dvd hit,hp.pos]

theorem alongPrime {A b p T : ℕ} (hp : p.Prime) (ha : 0<A) (pa : A<p) :
    T/p ≤ ((range T).filter (fun t => p∣A*t+b)).card := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have nz : (A:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => (Nat.not_le_of_gt pa) (Nat.le_of_dvd ha h)
  let z : ZMod p := -(b:ZMod p)/(A:ZMod p)
  let u := z.val
  have up : u<p := z.val_lt
  have hit : p∣A*u+b := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [show (u:ZMod p)=z from ZMod.natCast_zmod_val _]
    dsimp [z]; field_simp; ring
  let f (j : ℕ) := p*j+u
  have inj : Function.Injective f := by
    intro a b e
    change p*a+u=p*b+u at e
    exact Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_right_cancel e)
  have sub : (range (T/p)).image f ⊆ (range T).filter (fun t => p∣A*t+b) := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    have bound := Nat.mul_le_mul_left p (show j+1 ≤ T/p from mem_range.mp hj)
    have cap := Nat.mul_div_le T p
    rw [Nat.mul_add,Nat.mul_one] at bound
    refine mem_filter.mpr ⟨mem_range.mpr (by dsimp [f]; omega),?_⟩
    change p∣A*(p*j+u)+b
    rw [show A*(p*j+u)+b = p*(A*j)+(A*u+b) by ring]
    exact dvd_add (dvd_mul_right ..) hit
  have := card_le_card sub
  simpa [card_image_of_injective _ inj] using this

def giantPrime (B n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ B < p ∧ p ∣ n ∧ 2*n < p^2

open Classical in
theorem failuresFromBand {A b B x y T : ℕ} (ha : 0<A) (hb : 0<b) (ax : A≤x) (cut : B≤x)
    (top : y≤T) (barrier : 2*(A*T+b) ≤ x^2) :
    (T:ℝ)/2 * bandMass x y ≤
      (((range T).filter (fun t => giantPrime B (A*t+b))).card : ℝ) := by
  classical
  let S := primeBand x y
  let F (p : ℕ) := (range T).filter (fun t => p∣A*t+b)
  have small {t p : ℕ} (ht : t<T) (h : p∈S) : 2*(A*t+b) < p^2 := by
    have lo := (primeBand_mem.mp h).2.1
    have hT := Nat.mul_le_mul_left A ht.le
    have strict := Nat.pow_lt_pow_left lo (by decide : 2≠0)
    omega
  have dis : (S : Set ℕ).PairwiseDisjoint F := by
    intro p hp q hq different
    apply disjoint_left.mpr
    intro t h₁ h₂
    obtain ⟨ht,divp⟩ := mem_filter.mp h₁
    obtain ⟨_,divq⟩ := mem_filter.mp h₂
    obtain ⟨pp,lp,_⟩ := primeBand_mem.mp hp
    obtain ⟨qp,lq,_⟩ := primeBand_mem.mp hq
    have divs := ((Nat.coprime_primes pp qp).mpr different).mul_dvd_of_dvd_of_dvd divp divq
    have pos : 0 < A*t+b := by omega
    have bound := Nat.le_of_dvd pos divs
    have hT := Nat.mul_le_mul_left A (mem_range.mp ht).le
    have big := Nat.mul_le_mul (show x+1≤p by omega) (show x+1≤q by omega)
    nlinarith
  have cover : S.biUnion F ⊆ (range T).filter (fun t => giantPrime B (A*t+b)) := by
    intro t ht
    obtain ⟨p,hp,hit⟩ := mem_biUnion.mp ht
    obtain ⟨hr,hd⟩ := mem_filter.mp hit
    exact mem_filter.mpr ⟨hr,p,(primeBand_mem.mp hp).1,cut.trans_lt (primeBand_mem.mp hp).2.1,hd,
      small (mem_range.mp hr) hp⟩
  have bound (p : ℕ) (h : p∈S) : (T:ℝ)/2*(1/(p:ℝ)) ≤ (F p).card := by
    obtain ⟨prime,lo,hi⟩ := primeBand_mem.mp h
    have d := alongPrime (b:=b) (T:=T) prime ha (ax.trans_lt lo)
    have frac : 1 ≤ T/p := (Nat.le_div_iff_mul_le prime.pos).mpr (by simpa using hi.trans top)
    have next := Nat.lt_mul_div_succ T prime.pos
    have upper : T ≤ 2*(T/p)*p := by
      have scaled := Nat.mul_le_mul_left p (show T/p+1≤2*(T/p) by omega)
      nlinarith
    have r : (T:ℝ) ≤ 2*((T/p:ℕ):ℝ)*p := by exact_mod_cast upper
    have pp : (0:ℝ)<p := by exact_mod_cast prime.pos
    apply le_trans _ (show ((T/p:ℕ):ℝ) ≤ (F p).card by exact_mod_cast d)
    rw [mul_one_div]
    exact (div_le_iff₀ pp).mpr (by linarith)
  have total := card_le_card cover
  rw [card_biUnion dis] at total
  calc (T:ℝ)/2*bandMass x y = ∑ p ∈ S, (T:ℝ)/2*(1/(p:ℝ)) := by rw [bandMass,mul_sum]
       _ ≤ ∑ p ∈ S, ((F p).card:ℝ) := sum_le_sum bound
       _ ≤ _ := by exact_mod_cast total

#print axioms positiveBand
#print axioms failuresFromBand
end PrefixObstructions

namespace PrefixObstructions
open Finset

/-- A positive proportion of the terms of every fixed progression fail even
the zero-offset test. The density constant is independent of the progression. -/
open Classical in
theorem progression_giant_prime_density (A b B : ℕ) (ha : 0<A) (hb : 0<b) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀,
      3*T ≤ 224*((range T).filter (fun t => giantPrime B (A*t+b))).card := by
  let level := max 8 (max (A+b) B)
  have scale (z : ℕ) : z ≤ 4^(8*z) :=
    (Nat.lt_pow_self (by decide : 1<4) (n:=z)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨4^(8*level),?_⟩
  intro T ht
  let s := Nat.findGreatest (fun j => 4^(8*j)≤T) T
  have sLo : level ≤ s := Nat.le_findGreatest ((scale _).trans ht) ht
  have low : 4^(8*s) ≤ T := Nat.findGreatest_spec (P:=fun j => 4^(8*j)≤T)
    (m:=level) ((scale _).trans ht) ht
  have hi : T < 4^(8*(s+1)) := by
    by_contra! h
    have bound : s+1≤s := Nat.le_findGreatest ((scale _).trans h) h
    omega
  have hs : 8 ≤ s := (le_max_left ..).trans sLo
  have hab : A+b ≤ s := (le_max_left ..).trans ((le_max_right ..).trans sLo)
  have hB : B ≤ s := (le_max_right ..).trans ((le_max_right ..).trans sLo)
  have den : 2*(A+b) ≤ 4^s := calc
    _ ≤ 16*(s+1) := by omega
    _ ≤ 2^s := linearBelowPower hs
    _ ≤ 4^s := Nat.pow_le_pow_left (by decide) _
  have ax : A ≤ 4^(5*s) := calc
    _ ≤ 4^s := by omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have ymax : 4^(7*s) ≤ T := (Nat.pow_le_pow_right (by decide) (show 7*s≤8*s by omega)).trans low
  have big : 2*(A*T+b) ≤ (4^(5*s))^2 := calc
    _ ≤ 2*(A+b)*4^(8*(s+1)) := by
      have h₁ := Nat.mul_le_mul_left A hi.le
      have h₂ := Nat.le_mul_of_pos_right b (show 0<4^(8*(s+1)) by positivity)
      nlinarith only [h₁,h₂]
    _ ≤ 4^s*4^(8*(s+1)) := Nat.mul_le_mul_right _ den
    _ = 4^(s+8*(s+1)) := (pow_add ..).symm
    _ ≤ 4^((5*s)*2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := pow_mul ..
  have cut : B ≤ 4^(5*s) := hB.trans ((Nat.lt_pow_self (by decide : 1<4) (n:=s)).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega)))
  have failures := failuresFromBand ha hb ax cut ymax big
  have lower := mul_le_mul_of_nonneg_left (positiveBand hs) (show 0≤(T:ℝ)/2 by positivity)
  have bound := lower.trans failures
  exact_mod_cast (show 3*(T:ℝ) ≤ 224*(((range T).filter (fun t => giantPrime B (A*t+b))).card:ℝ) by
    linarith only [bound])

theorem progression_failure_density (A b : ℕ) (ha : 0 < A) (hb : 0 < b) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀,
      3*T ≤ 224*((range T).filter (fun t => ¬(A*t+b)∣(A*t+b).centralBinom)).card := by
  classical
  obtain ⟨T₀,bound⟩ := progression_giant_prime_density A b 0 ha hb
  refine ⟨T₀,fun T ht => (bound T ht).trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro t h
  obtain ⟨hr,p,prime,_,hit,sq⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hr,fun divides => noCarryLargeFactor prime hit sq (hit.trans divides)⟩

#print axioms progression_failure_density
#print axioms progression_giant_prime_density
end PrefixObstructions
