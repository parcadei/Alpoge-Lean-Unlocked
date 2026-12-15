module
public import P.NumberFieldDifferentialCondition_M52630
import P.DifferentiableThetaValue_M59562

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MeasureTheory MvPolynomial ComplexDifferentialRank Filter Topology

section Values

variable {g M : ℕ} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F} {s : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : Der_100 g M ≃ Der_100 g M}
  {ε : Der_100 g M → ℂ}

private theorem eval_hom_derivation_rank_polynomial (P : MvPolynomial (Der_100 g M) L)
    (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
      (fun c z => ε c * the_102 M τ z (σ c)) P z = twisted_theta_evaluation s τ σ ε P z := by
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) (fun c z => ε c * the_102 M τ z (σ c)) P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) = s := RingHom.ext fun _ => rfl
  rw [h3] at h2
  exact h2

private theorem polynomial_evaluation_mul (P Q : MvPolynomial (Der_100 g M) L)
    (z : Fin g → ℂ) :
    twisted_theta_evaluation s τ σ ε (P * Q) z =
      twisted_theta_evaluation s τ σ ε P z * twisted_theta_evaluation s τ σ ε Q z := by
  simp [twisted_theta_evaluation, MvPolynomial.eval₂_mul]

private theorem twisted_theta_add (P Q : MvPolynomial (Der_100 g M) L)
    (z : Fin g → ℂ) :
    twisted_theta_evaluation s τ σ ε (P + Q) z =
      twisted_theta_evaluation s τ σ ε P z + twisted_theta_evaluation s τ σ ε Q z := by
  simp [twisted_theta_evaluation, MvPolynomial.eval₂_add]

private theorem twisted_theta_eq_zero
    (exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε)
    {P : MvPolynomial (Der_100 g M) L} (h : ρ P = 0) (z : Fin g → ℂ) :
    twisted_theta_evaluation s τ σ ε P z = 0 := by
  have hP : P ∈ twisted_theta_relation_ideal L s τ M σ ε := by
    rw [← exists_det_difference_representation]
    exact h
  have h1 := congrFun (RingHom.mem_ker.1 hP) z
  rw [← eval_hom_derivation_rank_polynomial]
  exact h1

private theorem differentiable_theta_polynomial (hτ : Siegel_1 τ)
    (P : MvPolynomial (Der_100 g M) L) :
    Differentiable ℂ (twisted_theta_evaluation s τ σ ε P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : twisted_theta_evaluation s τ σ ε (MvPolynomial.C a) = fun _ => s a :=
      funext fun z => by simp [twisted_theta_evaluation]
    rw [this]
    exact differentiable_const _
  | add p q hp hq =>
    have : twisted_theta_evaluation s τ σ ε (p + q) =
        fun z => twisted_theta_evaluation s τ σ ε p z + twisted_theta_evaluation s τ σ ε q z :=
      funext fun z => twisted_theta_add p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : twisted_theta_evaluation s τ σ ε (p * MvPolynomial.X c) =
        fun z => twisted_theta_evaluation s τ σ ε p z * (ε c * the_102 M τ z (σ c)) := by
      funext z
      rw [polynomial_evaluation_mul]
      simp [twisted_theta_evaluation]
    rw [this]
    exact hp.mul ((differentiable_const _).mul (differentiable_theta_value hτ.2 (σ c)))

private theorem twisted_theta_eval_congr
    (exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε)
    {P Q : MvPolynomial (Der_100 g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    twisted_theta_evaluation s τ σ ε P z = twisted_theta_evaluation s τ σ ε Q z := by
  have h0 : ρ (P - Q) = 0 := by rw [map_sub, h, sub_self]
  have h1 := twisted_theta_eq_zero exists_det_difference_representation h0 z
  simp only [twisted_theta_evaluation, MvPolynomial.eval₂_sub] at h1 ⊢
  exact sub_eq_zero.1 h1

private theorem siegel_chart_of_local_analytic_data (hτ : Siegel_1 τ)
    (exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε)
    {P : MvPolynomial (Der_100 g M) L} (h : ρ P ≠ 0) :
    ∀ᵐ z, twisted_theta_evaluation s τ σ ε P z ≠ 0 := by
  refine ae_ne_zero_of_differentiable_1 (differentiable_theta_polynomial hτ P) ?_
  by_contra szp_100
  push Not at szp_100
  apply h
  have hP : P ∈ twisted_theta_relation_ideal L s τ M σ ε := by
    rw [twisted_theta_relation_ideal, RingHom.mem_ker]
    funext z
    rw [eval_hom_derivation_rank_polynomial]
    exact szp_100 z
  rw [← exists_det_difference_representation] at hP
  exact hP

private def theta_specialization_locus (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ)
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (k : F) : Set (Fin g → ℂ) :=
  {u | ∃ AB : MvPolynomial (Der_100 g M) L × MvPolynomial (Der_100 g M) L,
    ρ AB.2 ≠ 0 ∧ k = ρ AB.1 / ρ AB.2 ∧ twisted_theta_evaluation s τ σ ε AB.2 u ≠ 0}

open Classical in
private def transformed_theta_value (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ)
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (k : F) (u : Fin g → ℂ) : ℂ :=
  if h : u ∈ theta_specialization_locus s τ σ ε ρ k then
    twisted_theta_evaluation s τ σ ε h.choose.1 u / twisted_theta_evaluation s τ σ ε h.choose.2 u
  else 0

private theorem transformed_theta_eq_twisted (exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε)
    {k : F} {A B : MvPolynomial (Der_100 g M) L} (hB : ρ B ≠ 0) (hk : k = ρ A / ρ B)
    {u : Fin g → ℂ} (h_ne_zero_1238 : twisted_theta_evaluation s τ σ ε B u ≠ 0) :
    transformed_theta_value s τ σ ε ρ k u = twisted_theta_evaluation s τ σ ε A u / twisted_theta_evaluation s τ σ ε B u := by
  have hu : u ∈ theta_specialization_locus s τ σ ε ρ k := ⟨(A, B), hB, hk, h_ne_zero_1238⟩
  rw [transformed_theta_value, dite_eq_left hu]
  obtain ⟨hB', hk', h_loc_10701⟩ := hu.choose_spec
  have h_loc_4251 : ρ (hu.choose.1 * B) = ρ (A * hu.choose.2) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hB' hB).1 (hk'.symm.trans hk)
  have h1 := twisted_theta_eval_congr exists_det_difference_representation h_loc_4251 u
  rw [polynomial_evaluation_mul, polynomial_evaluation_mul] at h1
  rw [div_eq_div_iff h_loc_10701 h_ne_zero_1238]
  exact h1

private theorem is_open_twisted_theta_ne_zero (hτ : Siegel_1 τ)
    (B : MvPolynomial (Der_100 g M) L) :
    IsOpen {u | twisted_theta_evaluation s τ σ ε B u ≠ 0} :=
  isOpen_ne_fun (differentiable_theta_polynomial hτ B).continuous continuous_const

private theorem is_open_theta_specialization_locus (hτ : Siegel_1 τ) (k : F) :
    IsOpen (theta_specialization_locus s τ σ ε ρ k) := by
  rw [isOpen_iff_mem_nhds]
  rintro u ⟨AB, hB, hk, h_ne_zero_1238⟩
  exact Filter.mem_of_superset ((is_open_twisted_theta_ne_zero hτ AB.2).mem_nhds h_ne_zero_1238)
    fun v wed_100 => ⟨AB, hB, hk, wed_100⟩

private theorem transformed_theta_value_of_ne_zero (hτ : Siegel_1 τ)
    (exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε)
    {k : F} {A B : MvPolynomial (Der_100 g M) L} (hB : ρ B ≠ 0) (hk : k = ρ A / ρ B)
    {u : Fin g → ℂ} (h_ne_zero_1238 : twisted_theta_evaluation s τ σ ε B u ≠ 0) :
    transformed_theta_value s τ σ ε ρ k =ᶠ[𝓝 u]
      fun v => twisted_theta_evaluation s τ σ ε A v / twisted_theta_evaluation s τ σ ε B v := by
  filter_upwards [(is_open_twisted_theta_ne_zero hτ B).mem_nhds h_ne_zero_1238] with v wed_100
  exact transformed_theta_eq_twisted exists_det_difference_representation hB hk wed_100

private theorem differentiable_at_transformed_theta_value (hτ : Siegel_1 τ)
    (exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε) {k : F} {u : Fin g → ℂ}
    (hu : u ∈ theta_specialization_locus s τ σ ε ρ k) :
    DifferentiableAt ℂ (transformed_theta_value s τ σ ε ρ k) u := by
  obtain ⟨⟨A, B⟩, hB, hk, h_ne_zero_1238⟩ := hu
  have hd : DifferentiableAt ℂ
      (fun v => twisted_theta_evaluation s τ σ ε A v / twisted_theta_evaluation s τ σ ε B v) u := by
    simp only [div_eq_mul_inv]
    exact ((differentiable_theta_polynomial hτ A) u).fun_mul
      (((differentiable_theta_polynomial hτ B) u).fun_inv h_ne_zero_1238)
  exact hd.congr_of_eventuallyEq (transformed_theta_value_of_ne_zero hτ exists_det_difference_representation hB hk h_ne_zero_1238)

private theorem exists_polynomial_of_fraction (hτ : Siegel_1 τ)
    (exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε) {k : F}
    (hex : ∃ PQ : MvPolynomial (Der_100 g M) L × MvPolynomial (Der_100 g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2) :
    ∃ Q : MvPolynomial (Der_100 g M) L, (∀ᵐ u, twisted_theta_evaluation s τ σ ε Q u ≠ 0) ∧
      ∀ u, twisted_theta_evaluation s τ σ ε Q u ≠ 0 →
        twisted_period_evaluation s τ σ ε ρ k =ᶠ[𝓝 u] transformed_theta_value s τ σ ε ρ k := by
  refine ⟨hex.choose.2, siegel_chart_of_local_analytic_data hτ exists_det_difference_representation hex.choose_spec.1, fun u hu => ?_⟩
  have h_loc_24996 : twisted_period_evaluation s τ σ ε ρ k = fun v =>
      twisted_theta_evaluation s τ σ ε hex.choose.1 v / twisted_theta_evaluation s τ σ ε hex.choose.2 v := by
    funext v
    rw [twisted_period_evaluation, dite_eq_left hex]
  rw [h_loc_24996]
  exact (transformed_theta_value_of_ne_zero hτ exists_det_difference_representation hex.choose_spec.1 hex.choose_spec.2 hu).symm

end Values

section Points

variable {g M : ℕ} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F} {s : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : Der_100 g M ≃ Der_100 g M}
  {ε : Der_100 g M → ℂ}

private theorem eval_homogeneous_mul_1 {S : Type} [CommSemiring S] (f : L →+* S) {d : ℕ}
    {B : MvPolynomial (Der_100 g M) L} (hB : B.IsHomogeneous d) (a : S)
    (x : Der_100 g M → S) :
    eval₂ f (fun c => a * x c) B = a ^ d * eval₂ f x B := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, e i = d := by
    rw [← Finsupp.degree_eq_sum]
    by_contra h
    exact (mem_support_iff.mp he) (hB.coeff_eq_zero h)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

private def model_eval_hom {hM : 0 < M} (m : AffineFunctionFieldModel L (evaluation_field hM ρ) g) :
    m.ring →ₐ[L] F :=
  (evaluation_field hM ρ).val.comp m.ring.val

private theorem evaluation_map_injective {hM : 0 < M}
    (m : AffineFunctionFieldModel L (evaluation_field hM ρ) g) : Function.Injective (model_eval_hom m) :=
  Subtype.val_injective.comp Subtype.val_injective

private theorem evaluation_coordinate_aeval {hM : 0 < M}
    {m : AffineFunctionFieldModel L (evaluation_field hM ρ) g} (hm : ∀ c, evaluation_coordinate hM ρ c ∈ m.ring)
    {d : ℕ} {B : MvPolynomial (Der_100 g M) L} (hB : B.IsHomogeneous d) :
    model_eval_hom m (aeval (fun c => (⟨evaluation_coordinate hM ρ c, hm c⟩ : m.ring)) B) =
      ρ B / ρ (X (standard_derivation_conditions hM)) ^ d := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have ht : (fun c => model_eval_hom m (⟨evaluation_coordinate hM ρ c, hm c⟩ : m.ring)) =
      fun c => (ρ (X (standard_derivation_conditions hM)))⁻¹ * ρ (X c) := by
    funext c
    exact div_eq_inv_mul _ _
  rw [ht, aeval_def, eval_homogeneous_mul_1 _ hB, ← aeval_def, inv_pow, inv_mul_eq_div]
  congr 1
  exact (DFunLike.congr_fun (aeval_unique ρ) B).symm

private theorem aeval_eq_zero_of_mem_kernel {hM : 0 < M}
    {m : AffineFunctionFieldModel L (evaluation_field hM ρ) g} (hm : ∀ c, evaluation_coordinate hM ρ c ∈ m.ring)
    (hhom : ∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ)
    {P : MvPolynomial (Der_100 g M) L} (hP : P ∈ RingHom.ker ρ) :
    aeval (fun c => (⟨evaluation_coordinate hM ρ c, hm c⟩ : m.ring)) P = 0 := by
  apply evaluation_map_injective m
  rw [map_zero, ← MvPolynomial.sum_homogeneousComponent P, map_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [evaluation_coordinate_aeval hm (homogeneousComponent_isHomogeneous i P),
    RingHom.mem_ker.1 (hhom P hP i), zero_div]

private theorem theta_value_eq_one [IsEmpty (Fin g)] (z : Fin g → ℂ)
    (c : Der_100 g M) : the_102 M τ z c = 1 := by
  rw [the_102, tsum_eq_single 0 fun n hn => absurd (Subsingleton.elim n 0) hn]
  simp [dotProduct]

private theorem evaluation_coordinate_ne_zero (hM : 0 < M)
    (exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε) (hε : ∀ c, ‖ε c‖ = 1)
    (m : AffineFunctionFieldModel L (evaluation_field hM ρ) g) : ρ (X (standard_derivation_conditions hM)) ≠ 0 := by
  intro h0
  have hbot : ∀ k : evaluation_field hM ρ, ∃ a : L, algebraMap L _ a = k := by
    intro k
    have hle : evaluation_field hM ρ ≤ ⊥ := by
      rw [evaluation_field, IntermediateField.adjoin_le_iff]
      rintro _ ⟨c, rfl⟩
      have h_loc_23187 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0 := h0
      simp only [h_loc_23187, div_zero]
      exact zero_mem _
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 (hle k.2)
    exact ⟨a, Subtype.ext ha⟩
  have hempty : IsEmpty (Fin g) := ⟨fun j => by
    obtain ⟨a, ha⟩ := hbot (m.coord j)
    apply m.isTranscendenceBasis.1.transcendental j
    rw [← ha]
    exact isAlgebraic_algebraMap a⟩
  have h1 := twisted_theta_eq_zero (σ := σ) (ε := ε) exists_det_difference_representation h0 0
  rw [twisted_theta_evaluation, eval₂_X, theta_value_eq_one, mul_one] at h1
  have h2 := hε (standard_derivation_conditions hM)
  rw [h1, norm_zero] at h2
  exact zero_ne_one h2

private theorem evaluation_image_transfer (hM : 0 < M) (hτ : Siegel_1 τ)
    (hshift : arithmetic_derivation_condition_1) (h_loc_2777 : derivation_rank_bound)
    (exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε)
    (hhom : ∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ)
    (himage : coordinate_derivation_condition ρ s τ σ ε) {m : AffineFunctionFieldModel L (evaluation_field hM ρ) g}
    (h_loc_84 : evaluation_field_affine_model_condition hM m) (h_loc_24386 : ρ (X (standard_derivation_conditions hM)) ≠ 0)
    (φ : m.ring →+* ℂ) (hφ : φ.comp (algebraMap L m.ring) = s) :
    ∃ u ∈ period_neighborhood τ M, ∀ r : m.ring,
      u ∈ theta_specialization_locus s τ σ ε ρ ((r : evaluation_field hM ρ) : F) ∧
        φ r = transformed_theta_value s τ σ ε ρ ((r : evaluation_field hM ρ) : F) u := by
  set w := ρ (X (standard_derivation_conditions hM)) with hw
  let t : Der_100 g M → m.ring := fun c => ⟨evaluation_coordinate hM ρ c, h_loc_84.1 c⟩
  let p : Der_100 g M → ℂ := fun c => φ (t c)
  have hφa : ∀ P, φ (aeval t P) = eval₂ s p P := by
    intro P
    rw [aeval_def, eval₂_comp_left, hφ]
    rfl
  have exc_101 : t (standard_derivation_conditions hM) = 1 := by
    apply evaluation_map_injective m
    rw [map_one]
    exact div_self h_loc_24386
  have hp0 : p ≠ 0 := by
    intro h
    have h1 := congrFun h (standard_derivation_conditions hM)
    simp only [p, exc_101, map_one, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have h_mem_1302 : ∀ P ∈ RingHom.ker ρ, eval₂ s p P = 0 := by
    intro P hP
    rw [← hφa, aeval_eq_zero_of_mem_kernel h_loc_84.1 hhom hP, map_zero]
  obtain ⟨z, κ, hκ, hpz⟩ := himage p hp0 h_mem_1302
  obtain ⟨a, b, hab⟩ := hshift g M τ hM hτ z
  obtain ⟨e, he, h_le_5623⟩ := h_loc_2777 g M τ σ ε hM hτ z a b
  refine ⟨z + period_lattice_vector_3 τ M a b, hab, fun r => ?_⟩
  set u := z + period_lattice_vector_3 τ M a b with hu
  have h_loc_17970 : p = fun c => (κ * e⁻¹) * twisted_theta_coordinates M τ σ ε u c := by
    funext c
    have h1 := congrFun hpz c
    have h2 := congrFun h_le_5623 c
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [h1, h2, mul_assoc κ, inv_mul_cancel_left₀ he]
  have com_102 : ∀ {d : ℕ} {A : MvPolynomial (Der_100 g M) L}, A.IsHomogeneous d →
      eval₂ s p A = (κ * e⁻¹) ^ d * twisted_theta_evaluation s τ σ ε A u := by
    intro d A hA
    rw [h_loc_17970, eval_homogeneous_mul_1 s hA]
    rfl
  obtain ⟨d, A, B, hA, hB, h_loc_19218, hr, β, hβ, h_le_2881⟩ := h_loc_84.2 (r : evaluation_field hM ρ) r.2
  have h_loc_18223 : w ^ d ≠ 0 := pow_ne_zero _ h_loc_24386
  have hBt : model_eval_hom m (aeval t B) = ρ B / w ^ d := evaluation_coordinate_aeval h_loc_84.1 hB
  have h_loc_14065 : model_eval_hom m (aeval t A) = ρ A / w ^ d := evaluation_coordinate_aeval h_loc_84.1 hA
  have hinv : aeval t B * (⟨β, hβ⟩ : m.ring) = 1 := by
    apply evaluation_map_injective m
    rw [map_mul, map_one, hBt]
    change ρ B / w ^ d * ((β : evaluation_field hM ρ) : F) = 1
    rw [h_le_2881, ← hw]
    field_simp
  have h_loc_7462 : r * aeval t B = aeval t A := by
    apply evaluation_map_injective m
    rw [map_mul, hBt, h_loc_14065]
    change ((r : evaluation_field hM ρ) : F) * (ρ B / w ^ d) = ρ A / w ^ d
    rw [hr]
    field_simp
  have h_ne_zero_686 : φ (aeval t B) ≠ 0 := by
    intro h
    have h1 := congrArg φ hinv
    rw [map_mul, h, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have h_ne_zero_1238 : twisted_theta_evaluation s τ σ ε B u ≠ 0 := by
    intro h
    apply h_ne_zero_686
    rw [hφa, com_102 hB, h, mul_zero]
  have hk : (κ * e⁻¹) ^ d ≠ 0 := pow_ne_zero _ (mul_ne_zero hκ (inv_ne_zero he))
  have h_loc_7355 : φ r = twisted_theta_evaluation s τ σ ε A u / twisted_theta_evaluation s τ σ ε B u := by
    have h1 := congrArg φ h_loc_7462
    rw [map_mul, hφa, hφa, com_102 hB, com_102 hA] at h1
    rw [eq_div_iff h_ne_zero_1238]
    apply mul_left_cancel₀ hk
    linear_combination h1
  exact ⟨⟨(A, B), h_loc_19218, hr, h_ne_zero_1238⟩, by rw [h_loc_7355, transformed_theta_eq_twisted exists_det_difference_representation h_loc_19218 hr h_ne_zero_1238]⟩

end Points

theorem number_field_differential_condition : arithmetic_differential_condition_5 := by
  intro hshift h_loc_2777 g M hM L _ F _ _ ρ s τ σ ε m hτ hε exists_det_difference_representation hhom himage h_loc_84
  have h_loc_24386 := evaluation_coordinate_ne_zero hM exists_det_difference_representation hε m
  set arithmetic_parameter_bound_3 : F := ((m.coeff : evaluation_field hM ρ) : F) with h_inj_66
  set modular_invariant_identity : Fin g → F := fun j => ((m.coord j : evaluation_field hM ρ) : F) with hxF
  set U := theta_specialization_locus s τ σ ε ρ arithmetic_parameter_bound_3 ∩ ⋂ j, theta_specialization_locus s τ σ ε ρ (modular_invariant_identity j) with hU
  set prepend_coordinate_pair : (Fin g → ℂ) → Fin g → ℂ := fun u j => transformed_theta_value s τ σ ε ρ (modular_invariant_identity j) u with h_loc_16121
  set H := transformed_theta_value s τ σ ε ρ arithmetic_parameter_bound_3 with hH
  refine ⟨U, prepend_coordinate_pair, H, ?_, ?_, ?_, ?_, ?_⟩
  · exact (is_open_theta_specialization_locus hτ _).inter (isOpen_iInter_of_finite fun j => is_open_theta_specialization_locus hτ _)
  · exact differentiableOn_pi.2 fun j u hu =>
      (differentiable_at_transformed_theta_value hτ exists_det_difference_representation (Set.mem_iInter.1 hu.2 j)).differentiableWithinAt
  · exact fun u hu => (differentiable_at_transformed_theta_value hτ exists_det_difference_representation hu.1).differentiableWithinAt
  · have hrep : ∀ r : m.ring, ∃ PQ : MvPolynomial (Der_100 g M) L ×
        MvPolynomial (Der_100 g M) L,
        ρ PQ.2 ≠ 0 ∧ ((r : evaluation_field hM ρ) : F) = ρ PQ.1 / ρ PQ.2 := by
      intro r
      obtain ⟨d, A, B, -, -, hB, hr, -⟩ := h_loc_84.2 (r : evaluation_field hM ρ) r.2
      exact ⟨(A, B), hB, hr⟩
    obtain ⟨ApproximateQuadraticForm, hQf, hf⟩ := exists_polynomial_of_fraction hτ exists_det_difference_representation (hrep m.coeff)
    choose h_loc_10924 hQx hx using fun j => exists_polynomial_of_fraction hτ exists_det_difference_representation (hrep (m.coord j))
    filter_upwards [hQf, ae_all_iff.2 hQx] with u hu1 hu2 _
    rw [evaluation_field_comparison, (hf u hu1).eq_of_nhds]
    congr 2
    ext j k
    simp only [Matrix.of_apply]
    rw [(hx j u (hu2 j)).fderiv_eq]
  · intro z
    choose h_arg_10086 h_mem_1873 h_mem_55 using fun φ : {φ : m.ring →+* ℂ //
        φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} =>
      evaluation_image_transfer hM hτ hshift h_loc_2777 exists_det_difference_representation hhom himage h_loc_84 h_loc_24386 φ.1 φ.2.1
    let ψ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} →
        {u // u ∈ U ∩ period_neighborhood τ M ∧ prepend_coordinate_pair u = z} := fun φ =>
      ⟨h_arg_10086 φ, ⟨⟨(h_mem_55 φ m.coeff).1, Set.mem_iInter.2 fun j => (h_mem_55 φ (m.coord j)).1⟩, h_mem_1873 φ⟩,
        funext fun j => (h_mem_55 φ (m.coord j)).2.symm.trans (φ.2.2 j)⟩
    have hinj : Function.Injective ψ := by
      intro φ₁ φ₂ h
      have hu : h_arg_10086 φ₁ = h_arg_10086 φ₂ := congrArg Subtype.val h
      apply Subtype.ext
      apply RingHom.ext
      intro r
      rw [(h_mem_55 φ₁ r).2, (h_mem_55 φ₂ r).2, hu]
    refine le_trans (le_of_eq (tsum_congr fun φ => ?_))
      (ENNReal.tsum_comp_le_tsum_of_injective hinj fun u => (‖H u.1‖₊ : ENNReal) ^ 2)
    rw [(h_mem_55 φ m.coeff).2]

end w_arith.AbelianHeights_1
