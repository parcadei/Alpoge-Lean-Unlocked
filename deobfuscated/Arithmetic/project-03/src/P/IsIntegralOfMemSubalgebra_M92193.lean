module
public import P.ExistsHomogeneousDotProduct_M38245

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace Frame

variable {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K}

private theorem binary_eval_eq_eval_two (x y : K) (P : F[X][Y]) :
    aevalAeval x y P = P.eval₂ (aeval x).toRingHom y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, eval₂_add]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

private theorem is_integral_of_mem_subalgebra_3 {S : Subalgebra F K} {x : K} (hx : x ∈ S) : IsIntegral S x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : S))

private theorem is_integral_of_monic_relation {R : Type*} [CommRing R] [Algebra R K] {p : K[X]} (hp : p.Monic)
    (hc : ∀ i, IsIntegral R (p.coeff i)) {v : K} (wed_100 : p.eval₂ (RingHom.id K) v = 0) :
    IsIntegral R v := by
  obtain ⟨q, hq, -, map_mod_principal⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integralClosure R K) K)
    ((lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  rw [← hq, eval₂_map, RingHom.id_comp] at wed_100
  exact isIntegral_trans v ⟨q, map_mod_principal, wed_100⟩

theorem exists_homogeneous_representatives {u : K} : η.plane_parametrization_condition u ↔ ∃ P : F[X][Y], P.Monic ∧ aevalAeval η.T u P = 0 := by
  let φ : F[X] →+* Algebra.adjoin F {η.T} :=
    (aeval (⟨η.T, Algebra.self_mem_adjoin_singleton F η.T⟩ : Algebra.adjoin F {η.T})).toRingHom
  have e : (algebraMap (Algebra.adjoin F {η.T}) K).comp φ = (aeval η.T).toRingHom :=
    ringHom_ext (fun a => by simp [φ]) (by simp [φ])
  simp_rw [binary_eval_eq_eval_two]
  constructor
  · rintro ⟨p, pm, hp⟩
    have hφ : Function.Surjective φ := by
      rintro ⟨a, ha⟩
      rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
      obtain ⟨q, rfl⟩ := ha
      exact ⟨q, Subtype.ext (by simp [φ, aeval_subalgebra_coe])⟩
    obtain ⟨q, hq, -, map_mod_principal⟩ := lifts_and_natDegree_eq_and_monic
      ((lifts_iff_coeff_lifts p).2 fun n => hφ _) pm
    exact ⟨q, map_mod_principal, by rw [← e, ← eval₂_map, hq]; exact hp⟩
  · rintro ⟨P, hP, hu⟩
    exact ⟨P.map φ, hP.map φ, by rw [eval₂_map, e]; exact hu⟩

private theorem inverse_parameter_integral_over_adjoin : IsIntegral (Algebra.adjoin F {η.T⁻¹}) η.T⁻¹ :=
  is_integral_of_mem_subalgebra_3 (Algebra.self_mem_adjoin_singleton F _)

private theorem local_value_condition_zero {D : ℕ} : η.local_value_condition D 0 :=
  ⟨isIntegral_zero, by rw [zero_div]; exact isIntegral_zero⟩

private theorem local_value_one : η.local_value_condition 0 1 :=
  ⟨isIntegral_one, by rw [pow_zero, div_one]; exact isIntegral_one⟩

private theorem local_value_parameter : η.local_value_condition 1 η.T :=
  ⟨is_integral_of_mem_subalgebra_3 (Algebra.self_mem_adjoin_singleton F _), by
    rw [pow_one, div_self η.transcendental.ne_zero]; exact isIntegral_one⟩

theorem local_value_condition.mono {D D' : ℕ} {u : K} (h : η.local_value_condition D u) (hD : D ≤ D') : η.local_value_condition D' u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hD
  refine ⟨h.1, ?_⟩
  rw [pow_add, ← div_div, div_eq_mul_inv _ (η.T ^ k), ← inv_pow]
  exact h.2.mul (inverse_parameter_integral_over_adjoin.pow k)

theorem local_value_condition.add {D : ℕ} {u w : K} (h : η.local_value_condition D u) (h' : η.local_value_condition D w) : η.local_value_condition D (u + w) :=
  ⟨IsIntegral.add h.1 h'.1, by rw [add_div]; exact h.2.add h'.2⟩

theorem local_value_condition.smul {D : ℕ} {u : K} (h : η.local_value_condition D u) (c : F) : η.local_value_condition D (c • u) :=
  ⟨IsIntegral.smul c h.1, by rw [smul_div_assoc]; exact h.2.smul c⟩

theorem local_value_condition.mul {D D' : ℕ} {u w : K} (h : η.local_value_condition D u) (h' : η.local_value_condition D' w) :
    η.local_value_condition (D + D') (u * w) :=
  ⟨IsIntegral.mul h.1 h'.1, by rw [pow_add, mul_div_mul_comm]; exact h.2.mul h'.2⟩

theorem local_value_condition.pow {D : ℕ} {u : K} (h : η.local_value_condition D u) (j : ℕ) : η.local_value_condition (j * D) (u ^ j) :=
  ⟨IsIntegral.pow h.1 j, by rw [Nat.mul_comm j D, pow_mul, ← div_pow]; exact h.2.pow j⟩

theorem local_value_sum {ι : Type*} {D : ℕ} (s : Finset ι) {u : ι → K} (h : ∀ i ∈ s, η.local_value_condition D (u i)) :
    η.local_value_condition D (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact local_value_condition_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem local_value_of_degree_le {D : ℕ} {Q : F[X]} (hQ : Q.natDegree ≤ D) : η.local_value_condition D (aeval η.T Q) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
  refine local_value_sum _ fun i hi => ((local_value_parameter.pow i).mono ?_).smul _
  rw [mul_one]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

theorem local_value_prod {ι : Type*} (s : Finset ι) {D : ι → ℕ} {u : ι → K} (h : ∀ i ∈ s, η.local_value_condition (D i) (u i)) :
    η.local_value_condition (∑ i ∈ s, D i) (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact local_value_one
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem local_value_prod_pow {ι : Type*} [Fintype ι] {D : ℕ} {u : ι → K} (h : ∀ i, η.local_value_condition D (u i))
    (γ : ι → ℕ) : η.local_value_condition ((∑ i, γ i) * D) (∏ i, u i ^ γ i) := by
  rw [Finset.sum_mul]
  exact local_value_prod Finset.univ fun i _ => (h i).pow (γ i)

theorem local_bound_of_coeff_degree {D : ℕ} {u : K} {P : F[X][Y]} (hP : P.Monic) (hu : aevalAeval η.T u P = 0)
    (hD : ∀ j, (P.coeff j).natDegree ≤ (P.natDegree - j) * D) : η.local_value_condition D u := by
  refine ⟨exists_homogeneous_representatives.2 ⟨P, hP, hu⟩, ?_⟩
  rw [binary_eval_eq_eval_two] at hu
  have scaled_root_bound : ((P.map (aeval η.T).toRingHom).scaleRoots (η.T⁻¹ ^ D)).eval₂ (RingHom.id K)
      (η.T⁻¹ ^ D * u) = 0 :=
    scaleRoots_eval₂_eq_zero (RingHom.id K) (by rw [eval₂_map, RingHom.id_comp]; exact hu)
  rw [div_eq_inv_mul, ← inv_pow]
  refine is_integral_of_monic_relation ((monic_scaleRoots_iff _).2 (hP.map _)) (fun i => ?_) scaled_root_bound
  rw [coeff_scaleRoots, hP.natDegree_map, coeff_map, ← pow_mul, inv_pow, ← div_eq_mul_inv,
    Nat.mul_comm D]
  exact (local_value_of_degree_le (hD i)).2

theorem local_value_condition_aeval_aeval {D : ℕ} {y : K} (hy : η.local_value_condition 1 y) {A : F[X][Y]}
    (hA : ∀ i j, (A.coeff j).coeff i ≠ 0 → i + j ≤ D) : η.local_value_condition D (aevalAeval η.T y A) := by
  rw [binary_eval_eq_eval_two, eval₂_eq_sum_range]
  refine local_value_sum _ fun j _ => ?_
  by_cases hj : j ≤ D
  · have hd : (A.coeff j).natDegree ≤ D - j := natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
      by_contra h0
      have := hA i j h0
      omega
    exact ((local_value_of_degree_le hd).mul (hy.pow j)).mono (by omega)
  · have h0 : A.coeff j = 0 := Polynomial.ext fun i => by
      rw [coeff_zero]
      by_contra h0
      have := hA i j h0
      omega
    rw [h0, map_zero, zero_mul]
    exact local_value_condition_zero

theorem local_value_of_mem_span {ι : Type*} {D k : ℕ} {b : ι → K} (h : ∀ i, η.local_value_condition D (η.triv k (b i))) {s : K}
    (hs : s ∈ Submodule.span F (Set.range b)) : η.local_value_condition D (η.triv k s) := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact h i
  | zero => rw [map_zero]; exact local_value_condition_zero
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | smul a x _ hx => rw [map_smul]; exact hx.smul a

end Frame

end w_arith.scalar_extension_condition_1
