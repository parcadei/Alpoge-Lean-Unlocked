module

public import P.PairedIntegralsEqDiagonal_M43883

public import P.EventuallyExistsAlgebraicModel_M18949

import P.MeasureComplFundamentalInterval_M70446

import P.FinCastInjective_M29996

import P.FinsetSumCharacterCongr_M94857

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.NormalizedActionData
export _root_.Ari_102.PrimeLocalAnalysis.NormalizedActionData (bilinear_eq_zero_of_linear_independent)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.NormalizedActionData
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
export _root_.Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6 (measure_compl_fundamental_interval map_finset_sum_character_1 log_circle_representative log_circle_class)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (IntegralFieldRealization exists_rescaled_parameter_bounds)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense]

open Set in
private theorem measurable_algebraic_model {p : ℕ} (c : ℝ) : Measurable (eventually_exists_algebraic_model p c) := by
  unfold eventually_exists_algebraic_model
  have h : Measurable fun μ : ℝ => ⌊Real.logb p (c * μ)⌋ :=
    Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_const_mul c)).div_const _)
  exact (measurable_const.mul measurable_id).div (measurable_from_top.comp h)

open Set in
private theorem pow_floor_logb_bounds {p : ℕ} [Fact p.Prime] {x : ℝ} (hx : 0 < x) :
    (p : ℝ) ^ ⌊Real.logb p x⌋ ≤ x ∧ x < (p : ℝ) ^ ⌊Real.logb p x⌋ * p := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  constructor
  · rw [← Real.rpow_intCast, ← Real.le_logb_iff_rpow_le hp hx]
    exact Int.floor_le _
  · rw [← Real.rpow_intCast, ← Real.rpow_add_one (by positivity), ← Real.logb_lt_iff_lt_rpow hp hx]
    exact Int.lt_floor_add_one _

open Set in
private theorem normalized_mul_mem_of_pos {p : ℕ} [Fact p.Prime] {c μ : ℝ} (h : 0 < c * μ) : eventually_exists_algebraic_model p c μ ∈ Ico 1 (p : ℝ) := by
  obtain ⟨h1, h2⟩ := pow_floor_logb_bounds (p := p) h
  have hpos : (0 : ℝ) < (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋ := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  unfold eventually_exists_algebraic_model
  constructor
  · rwa [le_div_iff₀ hpos, one_mul]
  · rw [div_lt_iff₀ hpos, mul_comm (p : ℝ)]
    exact h2

open Set in
private theorem normalized_mul_mem {p : ℕ} [Fact p.Prime] {c μ : ℝ} (hc : 0 < c) (hμ : μ ∈ Ico 1 (p : ℝ)) :
    eventually_exists_algebraic_model p c μ ∈ Ico 1 (p : ℝ) :=
  normalized_mul_mem_of_pos (mul_pos hc (lt_of_lt_of_le one_pos hμ.1))

open Set in
private theorem measurable_bounded_comp_scale {p : ℕ} [Fact p.Prime] {γ : ℝ → NNReal} (hγ : measurable_bounded_on_fundamental_interval p γ) {c : ℝ}
    (hc : 0 < c) : measurable_bounded_on_fundamental_interval p (γ ∘ eventually_exists_algebraic_model p c) := by
  refine ⟨hγ.1.comp (measurable_algebraic_model c), ?_⟩
  obtain ⟨b, hb⟩ := hγ.2
  refine ⟨b, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact hb ⟨_, normalized_mul_mem hc hμ, rfl⟩



private theorem pairing_finset_sum {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {σ τ : Type}
    {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} {K : Set X} (hK : AdditivePairingCone K)
    (hu : ∀ i ∈ s, u i ∈ K) (wed_100 : ∀ j ∈ t, v j ∈ K) :
    matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum t v) = ∑ i ∈ s, ∑ j ∈ t, matrix_family_bilinear_form (u i) (v j) := by
  rw [hK.sum_bilinear_form_le (hK.finset_sum_mem_cone hu) wed_100, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [matrix_family_pairing_comm, hK.sum_bilinear_form_le (wed_100 j hj) hu]
  exact Finset.sum_congr rfl fun i _ => matrix_family_pairing_comm _ _


open Set in
private theorem exists_singleton_residue_fiber {p N : ℕ} [NeZero p] (hN : N = p) (c : ZMod p) :
    ∃ j : Fin N, {i : Fin N | ((i : ℕ) : ZMod p) = c} = {j} := by
  subst hN
  refine ⟨⟨c.val, c.val_lt⟩, Set.ext fun i => ?_⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro rfl
    exact Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.2])
  · rintro rfl
    exact ZMod.natCast_zmod_val c

open Set in
private theorem uniformization_of_injective_indices {p : ℕ} [hp : Fact p.Prime] (hnm : Function.Injective (sum_sq_norm_inner_matrix_mul_vec_eq p)) {σ : Type} [Fintype σ]
    [DecidableEq σ]
    {n : σ → ℕ} (hn : Function.Injective n) : siegel_uniformization_1 fun ω α => exists_geometric_bound_of_generators p (n α) ω := by
  classical
  have two : 2 ≤ p := hp.out.two_le
  refine ⟨⟨Finset.univ.image fun α => sum_sq_norm_inner_matrix_mul_vec_eq p (n α), fun ω ω' h => funext fun α => ?_⟩, fun c => ?_⟩
  · simp only [exists_geometric_bound_of_generators]
    rw [h _ (by simp)]
  set S := Finset.univ.image fun α => sum_sq_norm_inner_matrix_mul_vec_eq p (n α)
  set T : (m : prime_measure_index) → Set (Fin (SizedAtLeastTwo.size m)) :=
    fun m => {i | ∀ α, sum_sq_norm_inner_matrix_mul_vec_eq p (n α) = m → ((i : ℕ) : ZMod p) = c α}
  have h_loc_4613 : {ω : characteristic_locus | (fun α => exists_geometric_bound_of_generators p (n α) ω) = c} = (S : Set prime_measure_index).pi T := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ,
      true_and, funext_iff, exists_geometric_bound_of_generators, T]
    constructor
    · rintro h m ⟨α, rfl⟩ β hβ
      rw [← hn (hnm hβ)]
      exact h β
    · exact fun h α => h _ ⟨α, rfl⟩ α rfl
  have factor : ∀ α, (PMF.uniformOfFintype (Fin (SizedAtLeastTwo.size (sum_sq_norm_inner_matrix_mul_vec_eq p (n α))))).toMeasure
      (T (sum_sq_norm_inner_matrix_mul_vec_eq p (n α))) = (p : ENNReal)⁻¹ := by
    intro α
    have hT : T (sum_sq_norm_inner_matrix_mul_vec_eq p (n α)) = {i : Fin (SizedAtLeastTwo.size (sum_sq_norm_inner_matrix_mul_vec_eq p (n α))) | ((i : ℕ) : ZMod p) = c α} := by
      ext i
      simp only [T, Set.mem_ofPred_eq]
      exact ⟨fun h => h α rfl, fun h β hβ => hn (hnm hβ) ▸ h⟩
    have hsize : SizedAtLeastTwo.size (sum_sq_norm_inner_matrix_mul_vec_eq p (n α)) = p := by
      change p - 2 + 2 = p
      omega
    obtain ⟨j, hj⟩ := exists_singleton_residue_fiber hsize (c α)
    rw [hT, hj, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      PMF.uniformOfFintype_apply, Fintype.card_fin, hsize]
  have hinj : Set.InjOn (fun α => sum_sq_norm_inner_matrix_mul_vec_eq p (n α)) (Finset.univ : Finset σ) := fun a _ b _ h => hn (hnm h)
  rw [thi_100, h_loc_4613, Measure.real, IntegralFieldRealization, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete),
    Finset.prod_image hinj]
  simp only [factor, Finset.prod_const, Finset.card_univ, Fintype.card_fun, ZMod.card]
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, one_div, inv_pow]

open Set in
private theorem single_basis_generator_eq {p : ℕ} (k : ℕ) :
    gram_form_eq_quadratic_of_sum p (Function.Embedding.refl ℕ) (Finsupp.single k 1) = exists_geometric_bound_of_generators p k := by
  funext ω
  simp [gram_form_eq_quadratic_of_sum]

open Set in
private theorem siegel_uniformization_generators {p : ℕ} [Fact p.Prime] (k : ℕ) :
    siegel_uniformization_1 (exists_geometric_bound_of_generators p k) := by
  rw [← single_basis_generator_eq]
  exact PrimeMeasureBounds_6.uniformization_slice _ (by simp)

open Set in
private theorem residue_families_compatible_of_uniform {Γ : Type} [Fintype Γ] {Z Z' : characteristic_locus → Γ} (h : siegel_uniformization_1 Z) (h' : siegel_uniformization_1 Z') :
    residue_families_compatible Z Z' :=
  fun c => (h.2 c).trans (h'.2 c).symm

open Set in
private theorem log_normalized_mul {p : ℕ} [Fact p.Prime] {c μ : ℝ} (h : 0 < c * μ) :
    Real.log (eventually_exists_algebraic_model p c μ) = Real.log (c * μ) - ⌊Real.logb p (c * μ)⌋ * Real.log p := by
  have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold eventually_exists_algebraic_model
  rw [Real.log_div h.ne' (by positivity), Real.log_zpow]

open Set in
private theorem ae_mem_of_compl_measure_zero {p : ℕ} {m : Measure ℝ} (hm : m (Ico 1 (p : ℝ))ᶜ = 0) :
    ∀ᵐ μ ∂m, μ ∈ Ico 1 (p : ℝ) := by
  rw [ae_iff]; exact hm

open Set in
open scoped BoundedContinuousFunction in
private theorem is_closed_translation_stabilizer {L : ℝ} [Fact (0 < L)] (ν : Measure (AddCircle L))
    [IsFiniteMeasure ν] : IsClosed {g : AddCircle L | ν.map (g + ·) = ν} := by
  have key : {g : AddCircle L | ν.map (g + ·) = ν} =
      ⋂ f : AddCircle L →ᵇ ℝ, {g | ∫ x, f (g + x) ∂ν = ∫ x, f x ∂ν} := by
    ext g
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h f
      conv_rhs => rw [← h]
      rw [integral_map (measurable_const_add g).aemeasurable f.continuous.aestronglyMeasurable]
    · intro h
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
      rw [integral_map (measurable_const_add g).aemeasurable f.continuous.aestronglyMeasurable]
      exact h f
  rw [key]
  refine isClosed_iInter fun f => isClosed_eq ?_ continuous_const
  have hc := continuous_parametric_integral_of_continuous (μ := ν)
    (f := fun g x => f (g + x)) (by fun_prop) isCompact_univ
  simpa only [Measure.restrict_univ] using hc

open Set in
private def measure_stabilizer {L : ℝ} (ν : Measure (AddCircle L)) : AddSubgroup (AddCircle L) where
  carrier := {g | ν.map (g + ·) = ν}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [mem_ofPred_eq] at *
    have : (fun x => a + b + x) = (a + ·) ∘ (b + ·) := by ext x; simp [add_assoc]
    rw [this, ← Measure.map_map (measurable_const_add a) (measurable_const_add b), hb, ha]
  neg_mem' := by
    intro a ha
    simp only [mem_ofPred_eq] at *
    conv_lhs => rw [← ha]
    rw [Measure.map_map (measurable_const_add _) (measurable_const_add a)]
    have : ((-a + ·) ∘ (a + ·)) = id := by ext x; simp
    rw [this, Measure.map_id]

open Set in
private theorem eq_volume_of_rotation_invariant_1 {L : ℝ} [Fact (0 < L)] {θ : AddCircle L}
    (hθ : DenseRange fun n : ℤ => n • θ) (ν : Measure (AddCircle L)) [IsFiniteMeasure ν]
    (hν : ν.map (θ + ·) = ν) (h_loc_18941 : ν univ = ENNReal.ofReal L) : ν = volume := by
  have szp_100 : ∀ g : AddCircle L, ν.map (g + ·) = ν := by
    have hsub : range (fun n : ℤ => n • θ) ⊆ {g | ν.map (g + ·) = ν} := by
      rintro _ ⟨n, rfl⟩
      exact (measure_stabilizer ν).zsmul_mem (show θ ∈ measure_stabilizer ν from hν) n
    intro g
    have := (is_closed_translation_stabilizer ν).closure_subset_iff.mpr hsub
    rw [hθ.closure_range] at this
    exact this (mem_univ g)
  have : ν.IsAddLeftInvariant := ⟨szp_100⟩
  have hs := Measure.isAddInvariant_eq_smul_of_compactSpace ν volume
  have hc : ν.addHaarScalarFactor volume = 1 := by
    have h := congrArg (fun μ : Measure (AddCircle L) => μ univ) hs
    simp only [Measure.smul_apply, AddCircle.measure_univ, h_loc_18941] at h
    have hL : ENNReal.ofReal L ≠ 0 := by simpa using (Fact.out : 0 < L)
    have h' : (1 : ENNReal) * ENNReal.ofReal L = (ν.addHaarScalarFactor volume : ENNReal) *
        ENNReal.ofReal L := by rw [one_mul]; exact h
    have := (ENNReal.mul_left_inj hL ENNReal.ofReal_ne_top).mp h'
    exact_mod_cast this.symm
  rw [hs, hc, one_smul]

open Set in
private theorem measurable_log_circle_class {p : ℕ} : Measurable (PrimeMeasureBounds_6.log_circle_class p) :=
  AddCircle.measurable_mk'.comp Real.measurable_log

open Set in
private theorem measurable_log_circle_inverse {p : ℕ} [Fact p.Prime] : Measurable (PrimeMeasureBounds_6.log_circle_representative p) :=
  Real.measurable_exp.comp (measurable_subtype_coe.comp (AddCircle.measurableEquivIco _ _).measurable)

open Set in
private theorem log_mem_ico {p : ℕ} {μ : ℝ} (hμ : μ ∈ Ico 1 (p : ℝ)) :
    Real.log μ ∈ Ico 0 (0 + Real.log p) :=
  ⟨Real.log_nonneg hμ.1, by rw [zero_add]; exact Real.log_lt_log (by linarith [hμ.1]) hμ.2⟩

open Set in
private theorem log_circle_inverse_apply {p : ℕ} [Fact p.Prime] {μ : ℝ} (hμ : μ ∈ Ico 1 (p : ℝ)) :
    PrimeMeasureBounds_6.log_circle_representative p (PrimeMeasureBounds_6.log_circle_class p μ) = μ := by
  show Real.exp ((AddCircle.equivIco (Real.log p) 0 (Real.log μ : AddCircle (Real.log p))) : ℝ) = μ
  rw [AddCircle.equivIco_coe_of_mem (log_mem_ico hμ), Real.exp_log (by linarith [hμ.1])]

open Set in
private theorem map_log_circle_inverse {p : ℕ} [Fact p.Prime] {m : Measure ℝ}
    (hm : m (Ico 1 (p : ℝ))ᶜ = 0) : (m.map (PrimeMeasureBounds_6.log_circle_class p)).map (PrimeMeasureBounds_6.log_circle_representative p) = m := by
  rw [Measure.map_map measurable_log_circle_inverse measurable_log_circle_class]
  conv_rhs => rw [← Measure.map_id (μ := m)]
  exact Measure.map_congr ((ae_mem_of_compl_measure_zero hm).mono fun μ hμ => log_circle_inverse_apply hμ)

open Set in
private theorem log_circle_class_mul_1 {p : ℕ} [Fact p.Prime] {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) :
    PrimeMeasureBounds_6.log_circle_class p (eventually_exists_algebraic_model p c μ) = PrimeMeasureBounds_6.log_circle_class p c + PrimeMeasureBounds_6.log_circle_class p μ := by
  show ((Real.log (eventually_exists_algebraic_model p c μ) : ℝ) : AddCircle (Real.log p)) = (Real.log c : AddCircle _) + (Real.log μ : AddCircle _)
  rw [log_normalized_mul (mul_pos hc hμ), Real.log_mul hc.ne' hμ.ne', ← zsmul_eq_mul, AddCircle.coe_sub,
    AddCircle.coe_add, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, zsmul_zero, sub_zero]

open Set in
private theorem map_log_real_line_measure_1 {p : ℕ} [Fact p.Prime] :
    (rea_101 p).map Real.log = volume.restrict (Ico 0 (0 + Real.log p)) := by
  ext s hs
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [Measure.map_apply Real.measurable_log hs, Measure.restrict_apply hs]
  unfold rea_101
  rw [withDensity_apply _ (Real.measurable_log hs), Measure.restrict_restrict (Real.measurable_log hs)]
  have himage : Real.log ⁻¹' s ∩ Ico 1 (p : ℝ) = Real.exp '' (s ∩ Ico 0 (0 + Real.log p)) := by
    ext x
    constructor
    · rintro ⟨hx, hxI⟩
      exact ⟨Real.log x, ⟨hx, log_mem_ico hxI⟩, Real.exp_log (by linarith [hxI.1])⟩
    · rintro ⟨y, ⟨hy, hy0, hyp⟩, rfl⟩
      rw [zero_add] at hyp
      refine ⟨by simpa using hy, Real.one_le_exp hy0, ?_⟩
      calc Real.exp y < Real.exp (Real.log p) := Real.exp_lt_exp.mpr hyp
        _ = p := Real.exp_log hp
  rw [himage, lintegral_image_eq_lintegral_abs_deriv_mul (hs.inter measurableSet_Ico)
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  rw [← setLIntegral_one]
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ico) fun x _ => ?_
  rw [abs_of_pos (Real.exp_pos x), ← ENNReal.ofReal_mul (Real.exp_pos x).le,
    mul_inv_cancel₀ (Real.exp_pos x).ne', ENNReal.ofReal_one]

open Set in
private theorem map_log_circle_class_1 {p : ℕ} [Fact p.Prime] : (rea_101 p).map (PrimeMeasureBounds_6.log_circle_class p) = volume := by
  have h : PrimeMeasureBounds_6.log_circle_class p = ((↑) : ℝ → AddCircle (Real.log p)) ∘ Real.log := rfl
  rw [h, ← Measure.map_map AddCircle.measurable_mk' Real.measurable_log, map_log_real_line_measure_1,
    Measure.restrict_congr_set Ico_ae_eq_Ioc]
  exact (AddCircle.measurePreserving_mk (Real.log p) 0).map_eq

open Set in
private theorem dense_range_zsmul_log_sqrt_two_1 {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    DenseRange fun n : ℤ => n • PrimeMeasureBounds_6.log_circle_class p √2 := by
  rw [AddCircle.denseRange_zsmul_iff, addOrderOf_eq_zero_iff']
  intro n hn h
  change n • ((Real.log √2 : ℝ) : AddCircle (Real.log p)) = 0 at h
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [zsmul_eq_mul, nsmul_eq_mul, Real.log_sqrt (by norm_num)] at hk
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have mul_map_div_of_fixed : 0 < Real.log p := Real.log_pos hp1
  have exc_100 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have matrix_comparison_of_local_data : 0 < k := by
    by_contra matrix_comparison_of_local_data
    have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp matrix_comparison_of_local_data
    have h1 := mul_nonpos_of_nonpos_of_nonneg hk' mul_map_div_of_fixed.le
    have h2 : 0 < (n : ℝ) * (Real.log 2 / 2) := by positivity
    linarith
  lift k to ℕ using matrix_comparison_of_local_data.le
  push_cast at hk
  have heq : ((p ^ (2 * k) : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
    push_cast
    refine Real.log_injOn_pos (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity)) ?_
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hdvd : p ∣ 2 ^ n := by
    rw [← Nat.cast_inj.mp heq]
    exact dvd_pow_self p (by omega)
  have := Nat.le_of_dvd two_pos ((Fact.out : p.Prime).dvd_of_dvd_pow hdvd)
  omega

open Set in
private theorem integral_normalized_sqrt_two {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] (D : CommonMeasureFamily W)
    {γ : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) :
    ∫ μ, (γ μ : ℝ) * γ μ ∂D.m = ∫ μ, ((γ ∘ eventually_exists_algebraic_model p √2) μ : ℝ) * (γ ∘ eventually_exists_algebraic_model p √2) μ ∂D.m := by
  set t : (Σ _ : Unit, Fin 2) → ℕ ↪ ℕ :=
    fun a => ⟨fun k => 2 * k + a.2, fun k k' h => by simp only at h; omega⟩
  have hs : PrimeMeasureBounds_6.quadruple_pair_condition fun _ : Unit => Function.Embedding.refl ℕ :=
    fun a b hab => (hab (Subsingleton.elim a b)).elim
  have ht : PrimeMeasureBounds_6.quadruple_pair_condition t := by
    rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩ hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨k, rfl⟩ ⟨k', hk⟩
    change 2 * k' + (j : ℕ) = 2 * k + i at hk
    exact hij (by congr 1; exact Fin.ext (by omega))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, hx⟩ :=
    PrimeMeasureBounds_6.common_measure_subobject_bound (q := fun _ : Unit => 2) (fun _ => two_pos) hs ht D
  obtain ⟨h1, h2⟩ := hx () ⟨γ, hγ⟩
  have hγ' : measurable_bounded_on_fundamental_interval p (γ ∘ eventually_exists_algebraic_model p √2) := measurable_bounded_comp_scale hγ (by positivity)
  have h_mem_2460 : ∀ l : ℕ, (D.B (Function.Embedding.refl ℕ)).F (γ ∘ eventually_exists_algebraic_model p √2) (Finsupp.single l 1) =
      D.indicator_transform_at_six (γ ∘ eventually_exists_algebraic_model p √2) (exists_geometric_bound_of_generators p l) := fun l => by
    rw [D.link _ _ _ hγ' (by simp), single_basis_generator_eq]
  have hind : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : finite_coordinate_space p), Finsupp.single 1 1] :=
    LinearIndependent.pair_iff.2 fun a b h =>
      ⟨by simpa using DFunLike.congr_fun h 0, by simpa using DFunLike.congr_fun h 1⟩
  have h_loc_2977 := NormalizedActionData.bilinear_eq_zero_of_linear_independent (D.B (Function.Embedding.refl ℕ)) hγ' hγ' hind
  simp only [h_mem_2460] at h_loc_2977
  obtain ⟨K, hK, hmem, -⟩ := CommonMeasureFamily.flat D (E := fun l : Fin 2 => exists_geometric_bound_of_generators p l)
    (uniformization_of_injective_indices PrimeMeasureBounds_6.factorial_exp_bound_comp_injective Fin.val_injective)
  have hsum : MetricCone.matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun l : Fin 2 => D.indicator_transform_at_six (γ ∘ eventually_exists_algebraic_model p √2) (exists_geometric_bound_of_generators p l))
      (prime_power_fiber_scaling_finset_sum Finset.univ fun l : Fin 2 => D.indicator_transform_at_six (γ ∘ eventually_exists_algebraic_model p √2) (exists_geometric_bound_of_generators p l)) =
      2 * ∫ μ, ((γ ∘ eventually_exists_algebraic_model p √2) μ : ℝ) * (γ ∘ eventually_exists_algebraic_model p √2) μ ∂D.m := by
    rw [pairing_finset_sum hK (fun i _ => hmem _ i hγ') (fun i _ => hmem _ i hγ')]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, h_loc_2977, MetricCone.matrix_family_pairing_comm _ (D.indicator_transform_at_six _ (exists_geometric_bound_of_generators p 0)),
      CommonMeasureFamily.independent_sum_matrix_estimate D hγ' hγ' (siegel_uniformization_generators _)]
    ring
  have e := (Fin_101.pairing_map_map φ hφ (x ((), ⟨γ, hγ⟩)) (x ((), ⟨γ, hγ⟩))).trans
    (Fin_101.pairing_map_map ψ hψ (x ((), ⟨γ, hγ⟩)) (x ((), ⟨γ, hγ⟩))).symm
  rw [h1, h2, MetricCone.bilinear_form_smul_invariant, CommonMeasureFamily.independent_sum_matrix_estimate D hγ hγ (siegel_uniformization_generators _)] at e
  have core_of_structural_hypotheses : ∀ l : Fin 2, t ⟨(), l⟩ 0 = l := fun l => by
    change 2 * 0 + (l : ℕ) = l
    omega
  simp only [core_of_structural_hypotheses, Nat.cast_ofNat] at e
  have det_eq_weight_two_minor : ((NNReal.sqrt 2 : ℝ≥0) : ℝ) * NNReal.sqrt 2 = 2 := by
    rw [← NNReal.coe_mul, NNReal.mul_self_sqrt]
    norm_num
  rw [e, hsum, NNReal.coe_inv, ← mul_inv, det_eq_weight_two_minor]
  ring

set_option linter.unusedSectionVars false in
theorem CommonMeasureFamily.exists_joint_modular_model (D : CommonMeasureFamily W) {σ : Type} [Fintype σ] [DecidableEq σ] (q : σ → ℕ) (hq : ∀ α, 0 < q α)
    {E : σ → characteristic_locus → ZMod p} {E' : (Σ α, Fin (q α)) → characteristic_locus → ZMod p} (hE : siegel_uniformization_1 fun ω α => E α ω)
    (hle_121 : siegel_uniformization_1 fun ω a => E' a ω) : ∃ (M₀ : Fin_101.{0} (padic_matrix_set_transform p)) (φ ψ : M₀.toint_102.Hom W.M.toint_102)
      (hφ : ∀ S : M₀.Sub Unit, Fin_101.eta_100 (M := W.M) (φ.app Unit S) = Fin_101.eta_100 S)
      (hψ : ∀ S : M₀.Sub Unit, Fin_101.eta_100 (M := W.M) (ψ.app Unit S) = Fin_101.eta_100 S)
      (x x' : σ × {γ : ℝ → ℝ≥0 // measurable_bounded_on_fundamental_interval p γ} → M₀.F), Mri_100.Pai_100 x x' ∧ ∀ α γ,
        Fin_101.map_mem_cone_of_maps_generators φ hφ (x (α, γ)) = D.indicator_transform_at_six γ.1 (E α) ∧ Fin_101.map_mem_cone_of_maps_generators ψ hψ (x (α, γ)) =
          (NNReal.sqrt (q α))⁻¹ • prime_power_fiber_scaling_finset_sum Finset.univ fun l => D.indicator_transform_at_six (γ.1 ∘ eventually_exists_algebraic_model p √(q α)) (E' ⟨α, l⟩) := by
  have hnm := PrimeMeasureBounds_6.factorial_exp_bound_comp_injective (p := p)
  obtain ⟨s, hs⟩ := PrimeMeasureBounds_6.exists_quadruple_pair_embeddings σ
  obtain ⟨t, ht⟩ := PrimeMeasureBounds_6.exists_quadruple_pair_embeddings ((α : σ) × Fin (q α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', hc, hx⟩ := PrimeMeasureBounds_6.common_measure_subobject_bound hq hs ht D
  obtain ⟨g, hg⟩ := conj' (uniformization_of_injective_indices hnm (PrimeMeasureBounds_6.quadruple_pair_condition.fin_cast_injective hs)).1 hE.1
    (residue_families_compatible_of_uniform (uniformization_of_injective_indices hnm (PrimeMeasureBounds_6.quadruple_pair_condition.fin_cast_injective hs)) hE)
  obtain ⟨g', hg'⟩ := conj' (uniformization_of_injective_indices hnm (PrimeMeasureBounds_6.quadruple_pair_condition.fin_cast_injective ht)).1 hle_121.1
    (residue_families_compatible_of_uniform (uniformization_of_injective_indices hnm (PrimeMeasureBounds_6.quadruple_pair_condition.fin_cast_injective ht)) hle_121)
  have h_loc_10509 : ∀ α, E α = prime_power_lift_condition_reindex g (exists_geometric_bound_of_generators p (s α 0)) := fun α => funext fun ω => (congrFun (congrFun hg ω) α).symm
  have h_loc_6845 : ∀ a, E' a = prime_power_lift_condition_reindex g' (exists_geometric_bound_of_generators p (t a 0)) :=
    fun a => funext fun ω => (congrFun (congrFun hg' ω) a).symm
  refine ⟨M₀, (W.act.hom g).comp φ, (W.act.hom g').comp ψ, fun S => (W.ratio_multiplier_eq g Unit _).trans (hφ S),
    fun S => (W.ratio_multiplier_eq g' Unit _).trans (hψ S), x, x', hc, fun α γ => ⟨?_, ?_⟩⟩
  · change g • Fin_101.map_mem_cone_of_maps_generators φ hφ (x (α, γ)) = _
    rw [(hx α γ).1, D.eqv γ γ.2 g _ (siegel_uniformization_generators _), h_loc_10509]
  · change g' • Fin_101.map_mem_cone_of_maps_generators ψ hψ (x (α, γ)) = _
    rw [(hx α γ).2, NormalizedMeasureAction.smul_eq_left_mul_matrix, W.permutation_smul]
    congr 1
    refine (PrimeMeasureBounds_6.map_finset_sum_character_1 _ _ _ _).trans (congrArg _ (funext fun l => ?_))
    rw [h_loc_6845]
    exact D.eqv _ (measurable_bounded_comp_scale γ.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (hq α)))) g' _ (siegel_uniformization_generators _)

open Set in
theorem invariant_interval_measure_unique (hp : 3 ≤ p) (m : Measure ℝ) [IsFiniteMeasure m] (h0 : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (h1 : m.real Set.univ = Real.log p) (h : m.map (eventually_exists_algebraic_model p √2) = m) : m = rea_101 p := by
  have hinv : (m.map (PrimeMeasureBounds_6.log_circle_class p)).map (PrimeMeasureBounds_6.log_circle_class p √2 + ·) =
      m.map (PrimeMeasureBounds_6.log_circle_class p) := by
    rw [Measure.map_map (measurable_const_add _) measurable_log_circle_class]
    conv_rhs => rw [← h]
    rw [Measure.map_map measurable_log_circle_class (measurable_algebraic_model _)]
    refine Measure.map_congr ((ae_mem_of_compl_measure_zero h0).mono fun μ hμ => ?_)
    exact (log_circle_class_mul_1 (Real.sqrt_pos.mpr two_pos) (by linarith [hμ.1])).symm
  have h_loc_21736 : m.map (PrimeMeasureBounds_6.log_circle_class p) univ = ENNReal.ofReal (Real.log p) := by
    rw [Measure.map_apply measurable_log_circle_class MeasurableSet.univ, preimage_univ, ← h1,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hvol := eq_volume_of_rotation_invariant_1 (dense_range_zsmul_log_sqrt_two_1 hp) _ hinv h_loc_21736
  calc m = (m.map (PrimeMeasureBounds_6.log_circle_class p)).map (PrimeMeasureBounds_6.log_circle_representative p) := (map_log_circle_inverse h0).symm
    _ = ((rea_101 p).map (PrimeMeasureBounds_6.log_circle_class p)).map (PrimeMeasureBounds_6.log_circle_representative p) := by
      rw [hvol, map_log_circle_class_1]
    _ = rea_101 p := map_log_circle_inverse PrimeMeasureBounds_6.measure_compl_fundamental_interval

open Set in
theorem CommonMeasureFamily.measure_eq_real_line (D : CommonMeasureFamily W) (hp : 3 ≤ p) : D.m = rea_101 p := by
  obtain ⟨hfin, hsupp, h_loc_18941⟩ := CommonMeasureFamily.fundamental_measure_spec D
  refine invariant_interval_measure_unique hp D.m hsupp h_loc_18941 ?_
  have h_loc_21134 := measurable_algebraic_model (p := p) √2
  ext A hA
  have hγ : measurable_bounded_on_fundamental_interval p (A.indicator 1) :=
    ⟨measurable_one.indicator hA, ⟨1, by rintro _ ⟨μ, -, rfl⟩; by_cases h : μ ∈ A <;> simp [h]⟩⟩
  have key := integral_normalized_sqrt_two D hγ
  have hcomp : A.indicator (1 : ℝ → ℝ≥0) ∘ eventually_exists_algebraic_model p √2 = (eventually_exists_algebraic_model p √2 ⁻¹' A).indicator 1 := by
    funext μ
    by_cases h : eventually_exists_algebraic_model p √2 μ ∈ A <;> simp [h]
  have hsq : ∀ (B : Set ℝ) (μ : ℝ), ((B.indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) * ((B.indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) =
      B.indicator (1 : ℝ → ℝ) μ := by
    intro B μ
    by_cases h : μ ∈ B <;> simp [h]
  simp only [hcomp, hsq, integral_indicator_one hA, integral_indicator_one (h_loc_21134 hA)] at key
  rw [Measure.map_apply h_loc_21134 hA]
  rw [measureReal_def, measureReal_def] at key
  exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 key).symm

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
