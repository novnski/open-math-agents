import Mathlib

/-!
# First variations of inverse cyclotomic branches at odd prime order

This formalizes the local calculation in sarrazola's Left to Solve note 305000.
For every prime q ≥ 5, perturb Φ_q(z)=0 to Φ_q(z)=t along the positive
real axis. On a common right-neighborhood of zero, the branches through
the roots indexed by 1 and q-1 both have larger modulus than every
interior branch. The argument of the branch indexed by 1 has positive
derivative at zero.

The proof differentiates (X-1)Φ_q(X)=X^q-1, constructs local inverses,
and computes their radial and angular velocities through the complex
logarithm. The result concerns local root geometry. The simultaneous
selection of an integer endpoint in the Erdős 396 step remains open.
-/

namespace PrimeRootBranches
open Polynomial Complex Filter
open scoped Topology

theorem derivative_balance {q : ℕ} (hq : q.Prime) {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) :
    ζ*(cyclotomic q ℂ).derivative.eval ζ*(ζ-1) = (q:ℂ) := by
  let : Fact q.Prime := ⟨hq⟩
  have root : (cyclotomic q ℂ).eval ζ=0 := hz.isRoot_cyclotomic hq.pos
  have d := congrArg (fun P : ℂ[X] => P.derivative.eval ζ) (cyclotomic_prime_mul_X_sub_one ℂ q)
  simp only [derivative_mul,derivative_sub,derivative_X,derivative_one,sub_zero,derivative_X_pow,
    eval_add,eval_mul,eval_sub,eval_X,eval_one,eval_C,eval_pow,root,mul_one,add_zero] at d
  have power : ζ^(q-1)*ζ=1 := by rw [← pow_succ, Nat.sub_add_cancel hq.pos, hz.pow_eq_one]
  calc ζ*(cyclotomic q ℂ).derivative.eval ζ*(ζ-1)
       = ((cyclotomic q ℂ).derivative.eval ζ*(ζ-1))*ζ := by ring
     _ = ((q:ℂ)*ζ^(q-1))*ζ := by rw [d]
     _ = q := by rw [mul_assoc,power,mul_one]

theorem inverse_velocity {q : ℕ} (hq : q.Prime) {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) :
    ((cyclotomic q ℂ).derivative.eval ζ)⁻¹ / ζ = (ζ-1)/(q:ℂ) := by
  have rel := derivative_balance hq hz
  have q0 : (q:ℂ)≠0 := by exact_mod_cast hq.ne_zero
  have z0 : ζ≠0 := hz.ne_zero hq.ne_zero
  have p0 : (cyclotomic q ℂ).derivative.eval ζ ≠ 0 := by
    intro bad
    rw [bad,mul_zero,zero_mul] at rel
    exact q0 rel.symm
  field_simp
  linear_combination -rel

theorem local_branches {q : ℕ} (hq : q.Prime) {ζ : ℂ} (hz : IsPrimitiveRoot ζ q)
    (cut : ζ ∈ slitPlane) :
    ∃ g : ℂ → ℂ, g 0 = ζ ∧
      (∀ᶠ z in 𝓝 0, (cyclotomic q ℂ).eval (g z)=z) ∧
      HasStrictDerivAt g ((cyclotomic q ℂ).derivative.eval ζ)⁻¹ 0 ∧
      HasDerivAt (fun t : ℝ => Real.log ‖g t‖) ((ζ.re-1)/q) 0 ∧
      HasDerivAt (fun t : ℝ => (g t).arg) (ζ.im/q) 0 := by
  let P := cyclotomic q ℂ
  let f (z : ℂ) := P.eval z
  let d := P.derivative.eval ζ
  have zero : f ζ=0 := hz.isRoot_cyclotomic hq.pos
  have rel := derivative_balance hq hz
  have d0 : d≠0 := by
    intro bad
    change P.derivative.eval ζ=0 at bad
    change ζ*P.derivative.eval ζ*(ζ-1)=(q:ℂ) at rel
    rw [bad,mul_zero,zero_mul] at rel
    exact (by exact_mod_cast hq.ne_zero : (q:ℂ)≠0) rel.symm
  have derivF : HasStrictDerivAt f d ζ := P.hasStrictDerivAt ζ
  let g := derivF.localInverse f d ζ d0
  have origin : g 0=ζ := by
    rw [←zero]
    exact (derivF.eventually_left_inverse d0).self_of_nhds
  have inverse : ∀ᶠ z in 𝓝 0, f (g z)=z := zero ▸ derivF.eventually_right_inverse d0
  have derivG : HasStrictDerivAt g d⁻¹ 0 := zero ▸ derivF.to_localInverse d0
  have cutG : g 0∈slitPlane := origin ▸ cut
  have logG := (Complex.hasDerivAt_log cutG).comp 0 derivG.hasDerivAt
  have speed : (g 0)⁻¹*d⁻¹=(ζ-1)/(q:ℂ) := by
    rw [origin,mul_comm,← div_eq_mul_inv]
    exact inverse_velocity hq hz
  rw [speed] at logG
  have logDer : HasDerivAt (fun s : ℂ => Complex.log (g s)) ((ζ-1)/(q:ℂ)) ((0:ℝ):ℂ) := logG
  have imag := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 logDer.comp_ofReal
  refine ⟨g,origin,inverse,derivG,?_,?_⟩
  · simpa [Complex.log_re] using logDer.real_of_complex
  · simpa [Function.comp_def,Complex.log_im] using imag

#print axioms derivative_balance
#print axioms inverse_velocity
#print axioms local_branches
end PrimeRootBranches

namespace PrimeRootBranches
open Polynomial Complex Filter
open scoped Topology

noncomputable def angle (q k : ℕ) : ℝ := 2*Real.pi*k/q
noncomputable def root (q k : ℕ) : ℂ := Complex.exp ((angle q k : ℂ)*Complex.I)

theorem root_primitive {q k : ℕ} (prime : q.Prime) (hk : 0 < k) (lt : k < q) :
    IsPrimitiveRoot (root q k) q := by
  have cop : k.Coprime q := (prime.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt lt) (Nat.le_of_dvd hk h))).symm
  have a := Complex.isPrimitiveRoot_exp_of_coprime k q prime.ne_zero cop
  convert a using 1
  unfold root angle
  push_cast
  congr 1
  ring

lemma slit_of_primitive {q : ℕ} (prime : q.Prime) (q3 : 3 ≤ q) {ζ : ℂ}
    (hz : IsPrimitiveRoot ζ q) : ζ ∈ slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  right
  intro realRoot
  have e : ζ=(ζ.re:ℂ) := Complex.ext (by simp) (by simp [realRoot])
  have norm1 := hz.norm'_eq_one prime.ne_zero
  rw [e,Complex.norm_real,Real.norm_eq_abs] at norm1
  have sq : ζ.re^2=1 := by
    calc _ = |ζ.re|^2 := (sq_abs _).symm
         _ = 1 := by rw [norm1]; norm_num
  have eq : ζ^2=1 := by rw [e]; exact_mod_cast sq
  have d := hz.dvd_of_pow_eq_one 2 eq
  have le := Nat.le_of_dvd (by decide : 0<2) d
  omega

/-- Any choice of these analytic inverse branches has the same certified
radial and angular velocities at zero. -/
noncomputable def branch (q k : ℕ) : ℂ → ℂ := by
  classical
  exact if h : q.Prime ∧ 3 ≤ q ∧ 0 < k ∧ k < q then
    let primitive := root_primitive h.1 h.2.2.1 h.2.2.2
    Classical.choose (local_branches h.1 primitive (slit_of_primitive h.1 h.2.1 primitive))
  else id

theorem branch_properties {q k : ℕ} (prime : q.Prime) (q3 : 3 ≤ q) (hk : 0 < k) (lt : k < q) :
    branch q k 0=root q k ∧
    (∀ᶠ z in 𝓝 0, (cyclotomic q ℂ).eval (branch q k z)=z) ∧
    HasDerivAt (fun t : ℝ => Real.log ‖branch q k t‖) (((root q k).re-1)/q) 0 ∧
    HasDerivAt (fun t : ℝ => (branch q k t).arg) ((root q k).im/q) 0 := by
  let primitive := root_primitive prime hk lt
  have spec := Classical.choose_spec (local_branches prime primitive (slit_of_primitive prime q3 primitive))
  simpa only [branch,dif_pos (show q.Prime ∧ 3 ≤ q ∧ 0 < k ∧ k < q from ⟨prime,q3,hk,lt⟩)] using
    And.intro spec.1 (And.intro spec.2.1 spec.2.2.2)

lemma reflected_cos {q k : ℕ} (hq : 0<q) (hk : k ≤ q) :
    Real.cos (angle q k) = Real.cos (angle q (q-k)) := by
  have rel : angle q (q-k)=2*Real.pi-angle q k := by
    unfold angle
    rw [Nat.cast_sub hk]
    field_simp
  rw [rel,Real.cos_two_pi_sub]

theorem real_part_gap {q k : ℕ} (q5 : 5≤q) (hk : 2≤k) (top : k ≤ q-2) :
    (root q k).re < (root q 1).re := by
  have qr : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have half {j : ℕ} (j2 : 2 ≤ j) (jq : 2*j≤q) :
      Real.cos (angle q j) < Real.cos (angle q 1) := by
    have jr : (1:ℝ)<j := by exact_mod_cast j2
    have jqr : 2*(j:ℝ) ≤ q := by exact_mod_cast jq
    apply Real.cos_lt_cos_of_nonneg_of_le_pi
    · unfold angle; positivity
    · unfold angle
      apply (div_le_iff₀ qr).mpr
      nlinarith only [mul_le_mul_of_nonneg_left jqr Real.pi_pos.le]
    · unfold angle
      apply (div_lt_div_iff_of_pos_right qr).mpr
      push_cast
      nlinarith only [mul_lt_mul_of_pos_left jr (by positivity : (0:ℝ)<2*Real.pi)]
  simp only [root,Complex.exp_ofReal_mul_I_re]
  by_cases central : 2*k ≤ q
  · exact half hk central
  · rw [reflected_cos (q:=q) (k:=k) (by omega) (by omega)]
    exact half (by omega) (by omega)

theorem derivative_orders_branches {f g : ℝ → ℝ} {u v : ℝ}
    (same : f 0 = g 0) (df : HasDerivAt f u 0) (dg : HasDerivAt g v 0) (order : u<v) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f t < g t := by
  have d := (dg.sub df).hasDerivWithinAt (s:=Set.Ioi (0:ℝ))
  have lim := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ)∉Set.Ioi 0)).mp d
  have positive := lim.eventually (lt_mem_nhds (sub_pos.mpr order))
  filter_upwards [positive,self_mem_nhdsWithin] with t sl ht
  have inc := (slope_pos_iff_of_le (f:=fun x => g x - f x) (show 0≤t from le_of_lt ht)).mp sl
  simp only [same,sub_self,sub_pos] at inc
  exact inc

/-- Uniformly for every other primitive root, the pair k=1 and k=q-1
has strictly larger modulus for all sufficiently small positive t. -/
theorem outer_pair {q : ℕ} (prime : q.Prime) (q5 : 5 ≤ q) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ k ∈ Finset.Icc 2 (q-2),
      ‖branch q k t‖ < ‖branch q 1 t‖ ∧ ‖branch q k t‖ < ‖branch q (q-1) t‖ := by
  have q3 : 3 ≤ q := by omega
  have qr : 0<(q:ℝ) := by exact_mod_cast prime.pos
  have normPos {i : ℕ} (hi : 0 < i) (iq : i < q) : ∀ᶠ t : ℝ in 𝓝 0, 0 < ‖branch q i t‖ := by
    have pi := branch_properties prime q3 hi iq
    have p := local_branches prime (root_primitive prime hi iq)
      (slit_of_primitive prime q3 (root_primitive prime hi iq))
    have spec := Classical.choose_spec p
    have hg : ContinuousAt (fun t : ℝ => branch q i t) 0 := by
      have hc := spec.2.2.1.hasDerivAt.comp_ofReal.continuousAt
      simpa only [branch,dif_pos (show q.Prime ∧ 3 ≤ q ∧ 0 < i ∧ i < q from ⟨prime,q3,hi,iq⟩)] using hc
    apply hg.norm.eventually (lt_mem_nhds ?_)
    change 0 < ‖branch q i (0:ℂ)‖
    rw [pi.1,(root_primitive prime hi iq).norm'_eq_one prime.ne_zero]
    norm_num
  have point {i j : ℕ} (hi : 0 < i) (iq : i < q) (hj : 0 < j) (jq : j < q)
      (order : (root q i).re < (root q j).re) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, ‖branch q i t‖ < ‖branch q j t‖ := by
    have pi := branch_properties prime q3 hi iq
    have pj := branch_properties prime q3 hj jq
    have equal : Real.log ‖branch q i ((0:ℝ):ℂ)‖ = Real.log ‖branch q j ((0:ℝ):ℂ)‖ := by
      rw [Complex.ofReal_zero,pi.1,pj.1,(root_primitive prime hi iq).norm'_eq_one prime.ne_zero,
        (root_primitive prime hj jq).norm'_eq_one prime.ne_zero]
    have rising := derivative_orders_branches equal pi.2.2.1 pj.2.2.1
      ((div_lt_div_iff_of_pos_right qr).mpr (by linarith))
    filter_upwards [rising,(normPos hi iq).filter_mono nhdsWithin_le_nhds,(normPos hj jq).filter_mono nhdsWithin_le_nhds] with t r p p'
    exact (Real.log_lt_log_iff p p').mp r
  apply (Filter.eventually_all_finset (Finset.Icc 2 (q-2))).mpr
  intro k hk
  obtain ⟨lo,high⟩ := Finset.mem_Icc.mp hk
  have gap := real_part_gap q5 lo high
  have re : (root q (q-1)).re=(root q 1).re := by
    simp only [root,Complex.exp_ofReal_mul_I_re]
    exact (reflected_cos (q:=q) (k:=1) prime.pos (by omega)).symm
  exact (point (by omega) (by omega) (by omega) (by omega) gap).and
    (point (by omega) (by omega) (by omega) (by omega) (gap.trans_eq re.symm))

theorem upper_phase_positive {q : ℕ} (hq : 3 ≤ q) : 0 < (root q 1).im/q := by
  have qr : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  rw [root,Complex.exp_ofReal_mul_I_im]
  apply div_pos _ qr
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold angle; positivity
  · unfold angle
    apply (div_lt_iff₀ qr).mpr
    have h : (2:ℝ) < q := by exact_mod_cast hq
    push_cast
    nlinarith only [mul_lt_mul_of_pos_right h Real.pi_pos]

#print axioms upper_phase_positive
#print axioms branch_properties
#print axioms real_part_gap
#print axioms outer_pair
end PrimeRootBranches
