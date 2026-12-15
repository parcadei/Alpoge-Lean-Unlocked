module

public import P.IntegrableOnPosOfIntervalSupport_M15032
public import P.RealPlacePairingLowerBound_M08898
public import P.NonnegativeFamilyBoundAdd_M59085
public import P.ConeOfNonnegativeFamily_M90789
public import P.FinitePointModificationZero_M91008
public import P.MatrixBoundsOfEntrywiseApprox_M14974
public import P.LieRepresentationOfAdjointGeneration_M73837

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasureEstimates_5

open com_125 com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform ExtendedRiemannHypothesis_1.BlockNormalForm ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility com_125.PrimeResidues_8

variable {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ]

def filtration_data_of_injective_cast {k : ℕ} (ν : Fin k → ℤ) (v₀ : ℤ) : Fin (k + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) ν v₀

@[simp] theorem marked_embedding_cast_succ {k : ℕ} (ν : Fin k → ℤ) (v₀ : ℤ) (u : Fin k) : filtration_data_of_injective_cast ν v₀ u.castSucc = ν u := by
  simp [filtration_data_of_injective_cast]

@[simp] theorem marked_fiber_embedding_last {k : ℕ} (ν : Fin k → ℤ) (v₀ : ℤ) : filtration_data_of_injective_cast ν v₀ (Fin.last k) = v₀ := by
  simp [filtration_data_of_injective_cast]

open Classical in
theorem real_place_pairing_lower_bound_2 (w : com_125.FlatUltrafilterModel) (P : Nat.Primes) [Fact (P : ℕ).Prime] {k : ℕ} (ν : Fin k → ℤ) (s : ℤ)
    (zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F) (derivation_expansion_with_integral_remainder : (w.core P).W'.M.F) {b : ℝ}
    (hwit : b ≤ matrix_family_bilinear_form (real_place_factor (P : ℕ)
        (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) zc
        (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) derivation_expansion_with_integral_remainder)
    (z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F) (d : Fin k → ℝ) {δ' : ℝ}
    (hz : ∀ v, dist (z (projective_residue_tuple P ν v)) ((w.core P).exi_102 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ≤ d v)
    (y : (w.A.res P).M.F) (hy : dist y ((w.core P).exi_102 derivation_expansion_with_integral_remainder) ≤ δ') :
    b - ((∑ v, d v) * isi_100 y + δ' * ∑ v ∈ (Finset.univ.image fun v =>
        (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))), isi_100 (zc v)) ≤
      matrix_family_bilinear_form (finite_point_modification (P : ℕ) (Finset.univ.image (projective_residue_tuple P ν)) z ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) y := by
  set C : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with h_loc_13171
  set MonotoneOrbitBounds : Finset (OnePoint (prime_field_alg_closure P)) := Finset.univ.image (projective_residue_tuple P ν) with h_loc_15795
  set r := Ari_102.PrimeLocalAnalysis.exists_intermediate_field_with_indep_generators (P : ℕ) (K := prime_field_alg_closure P) with hr
  have hinj : Function.Injective r := r.injective
  have hinv : ∀ x, Function.invFun r (r x) = x := fun x => Function.leftInverse_invFun hinj x
  have h_lt_1259 : ∀ v, r (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = projective_residue_tuple P ν v := fun v => by
    rw [hr, exists_prime_frame_representative]; rfl
  have hC : C.map r = MonotoneOrbitBounds := by
    rw [h_loc_13171, h_loc_15795, Finset.map_eq_image, Finset.image_image]
    congr 1
  set z' : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F := fun t => (w.core P).exi_102 (zc (Function.invFun r t)) with hz'
  have hs : r (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) := by
    rw [hr, exists_prime_frame_representative]
  have e1 : matrix_family_bilinear_form (real_place_factor (P : ℕ) C zc (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) derivation_expansion_with_integral_remainder =
      matrix_family_bilinear_form (finite_point_modification (P : ℕ) MonotoneOrbitBounds z' ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) ((w.core P).exi_102 derivation_expansion_with_integral_remainder) := by
    rw [ExtendedRiemannHypothesis_1.BlockNormalForm.matrix_measure_condition.real_place_pairing w P C zc _ derivation_expansion_with_integral_remainder, hC, hs]
  have parameter_le : 0 ≤ δ' := dist_nonneg.trans hy
  have ind_103 : ∀ v, dist (z (projective_residue_tuple P ν v)) (z' (projective_residue_tuple P ν v)) ≤ d v := by
    intro v
    have : z' (projective_residue_tuple P ν v) = (w.core P).exi_102 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) := by
      rw [← h_lt_1259 v]
      exact congrArg (fun x => (w.core P).exi_102 (zc x)) (hinv _)
    rw [this]; exact hz v
  have hlip : dist (finite_point_modification (P : ℕ) MonotoneOrbitBounds z ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)))
      (finite_point_modification (P : ℕ) MonotoneOrbitBounds z' ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) ≤ ∑ v, d v := by
    refine (dist_finite_modification_le _ _ _ _ _).trans ?_
    rw [h_loc_15795]
    refine (Finset.sum_image_le_of_nonneg fun t _ => dist_nonneg).trans ?_
    exact Finset.sum_le_sum fun v _ => ind_103 v
  have hn' : isi_100 (finite_point_modification (P : ℕ) MonotoneOrbitBounds z' ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) ≤ ∑ v ∈ C, isi_100 (zc v) := by
    refine (finite_modification_le_sum _ _ _ _).trans (le_of_eq ?_)
    rw [← hC, Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ => ?_
    show isi_100 ((w.core P).exi_102 (zc (Function.invFun r (r v)))) = isi_100 (zc v)
    rw [hinv]
    exact (Core.preserves_pairing_and_invariant (w.core P) (zc v) (zc v)).2
  have m1 := pairing_sub_profile_bound y (finite_point_modification (P : ℕ) MonotoneOrbitBounds z ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)))
    (finite_point_modification (P : ℕ) MonotoneOrbitBounds z' ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)))
  have dot_product_singleton_words := pairing_sub_profile_bound (finite_point_modification (P : ℕ) MonotoneOrbitBounds z' ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) y ((w.core P).exi_102 derivation_expansion_with_integral_remainder)
  rw [matrix_family_pairing_comm y, matrix_family_pairing_comm y] at m1
  have a1 := neg_abs_le (matrix_family_bilinear_form (finite_point_modification (P : ℕ) MonotoneOrbitBounds z ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) y -
    matrix_family_bilinear_form (finite_point_modification (P : ℕ) MonotoneOrbitBounds z' ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) y)
  have a2 := neg_abs_le (matrix_family_bilinear_form (finite_point_modification (P : ℕ) MonotoneOrbitBounds z' ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) y -
    matrix_family_bilinear_form (finite_point_modification (P : ℕ) MonotoneOrbitBounds z' ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) ((w.core P).exi_102 derivation_expansion_with_integral_remainder))
  have hny := matrix_norm_nonneg y
  have evr_100 : isi_100 y * dist (finite_point_modification (P : ℕ) MonotoneOrbitBounds z ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)))
      (finite_point_modification (P : ℕ) MonotoneOrbitBounds z' ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) ≤ isi_100 y * (∑ v, d v) :=
    mul_le_mul_of_nonneg_left hlip hny
  have blm_100 : isi_100 (finite_point_modification (P : ℕ) MonotoneOrbitBounds z' ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) * dist y ((w.core P).exi_102 derivation_expansion_with_integral_remainder) ≤
      (∑ v ∈ C, isi_100 (zc v)) * δ' :=
    mul_le_mul hn' hy dist_nonneg ((matrix_norm_nonneg _).trans hn')
  rw [e1] at hwit
  nlinarith

open Classical in
theorem homogeneous_elimination_transform (w : com_125.FlatUltrafilterModel) (e : endpoint_order_condition Pl h_arg_11590 σ) (st : σ → ℕ → ℝ → ℝ≥0) (n : ℕ)
    (hst : ∀ α, nonnegative_function_family_bound n (st α)) (h_loc_20923 : scale_family_condition e st) (hle : ∀ α j μ, st α j μ ≤ 1)
    {lo hi Lp : ℝ} (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
    (hhi : hi ≤ 19 / 10 * lo) (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < Lp)
    (P : Nat.Primes) [Fact (P : ℕ).Prime] (h_le_1176 : 7 ≤ (P : ℕ)) (hLp : Lp ≤ P)
    (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) (hE : siegel_uniformization_1 fun o α => E α o)
    {k : ℕ} (hk : 3 ≤ k) (ν : Fin k → ℤ) (v₀ : ℤ)
    (hinj : Function.Injective fun u : Fin (k + 1) => ((filtration_data_of_injective_cast ν v₀ u : ℤ) : ZMod (P : ℕ)))
    (s : ℤ) (hs : ∀ u : Fin (k + 1), ((s : ℤ) : ZMod (P : ℕ)) ≠ ((filtration_data_of_injective_cast ν v₀ u : ℤ) : ZMod (P : ℕ)))
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (h_loc_18522 : (σ' : ℝ) ≤ lo)
    (x : Fin k → (w.A.res P).M.F) (x₀ y : (w.A.res P).M.F) {δ₁ δ₂ δ₃ δ : ℝ}
    (hx : ∀ u, ∃ map_partial_sum : (w.core P).W'.M.F, admissible_parameter map_partial_sum ∧
      dist (x u) ((w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
        (fun π => projective_residue_weight (w.sys P h_le_1176) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => sum_filtration_increments (w.sys P h_le_1176) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ map_partial_sum)) ≤ δ₁)
    (hx₀ : ∃ ev : (w.core P).W'.M.F, admissible_parameter ev ∧
      dist x₀ ((w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ
        (fun π => projective_residue_weight (w.sys P h_le_1176) n (pri_103 n fun _ => 1) 0 (E (e.up π)) (E (e.lo π))
          ((((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ⊞₂ ev)) ≤ δ₂)
    (hy : dist y ((w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
        (fun π => projective_residue_weight (w.sys P h_le_1176) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => sum_filtration_increments (w.sys P h_le_1176) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ δ₃)
    (z : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F)
    (hz : ∀ u : Fin k, dist (z (projective_residue_tuple P (filtration_data_of_injective_cast ν v₀) u.castSucc)) (σ' • x u) ≤ δ)
    (hz₀ : dist (z (projective_residue_tuple P (filtration_data_of_injective_cast ν v₀) (Fin.last k))) (lo.toNNReal • x₀) ≤ δ)
    (hp : 16 * (n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ))
    (h_loc_15676 : 8 * √(n : ℝ) * (σ' * ∑ u, (isi_100 (x u) + δ₁) + lo * (isi_100 x₀ + δ₂)) ≤ (P : ℕ)) :
    k * σ' * stage_measure_bound n st - aggregate_weight e n st + lo * family_scale_sum e n st - 2 * Fintype.card Pl -
        (((k + 1) * δ + k * σ' * δ₁ + lo * δ₂) * isi_100 y + δ₃ * (σ' * ∑ u, (isi_100 (x u) + δ₁) + lo * (isi_100 x₀ + δ₂))) ≤
      matrix_family_bilinear_form (finite_point_modification (P : ℕ) (Finset.univ.image (projective_residue_tuple P (filtration_data_of_injective_cast ν v₀))) z ((s : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) y := by
  classical
  have hle_130 : 0 ≤ lo := by linarith
  have h_loc_9612 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hle_130
  have h_loc_1831 : ∀ α, siegel_uniformization_1 (E α) := fun α =>
    hE.comp (prime_condition_of_surjective (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) α) fun x => ⟨fun _ => x, rfl⟩)
  have eva_108 : ∀ π, e.up π ≠ e.lo π := by
    intro π h
    have := e.injective h
    simp at this
  have h_loc_8693 : ∀ π, siegel_uniformization_1 (exi_114 (E (e.up π)) (E (e.lo π))) := by
    intro π
    refine hE.comp (prime_condition_of_surjective ((Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) (e.up π)).prod
      (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) (e.lo π))) fun x => ?_)
    refine ⟨fun α => if α = e.up π then x.1 else x.2, ?_⟩
    simp [(eva_108 π).symm]
  have hB1 : nonnegative_function_family_bound n (pri_103 n fun _ => (1 : ℝ≥0)) := by
    refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
    · unfold com_125.Cone.pri_103; split_ifs <;> exact measurable_const
    · unfold com_125.Cone.pri_103; split_ifs <;> simp
    · unfold com_125.Cone.pri_103; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
    · unfold com_125.Cone.pri_103; rw [if_neg (by omega)]
  have h_diff : nonnegative_function_family_bound n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have height_bound_scaled_monomial : ∀ (t : ℝ≥0) (v : OnePoint (ZMod (P : ℕ))),
      t • prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
        (fun π => projective_residue_weight (w.sys P h_le_1176) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => sum_filtration_increments (w.sys P h_le_1176) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) = prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
        (fun π => projective_residue_weight (w.sys P h_le_1176) n (t • st (e.up π)) (t • st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => sum_filtration_increments (w.sys P h_le_1176) n (t • st (e (Sum.inr i))) (E (e (Sum.inr i))))) := by
    intro t v
    rw [Ari_102.PrimeLocalAnalysis.smul_finset_sum_character]
    congr 1
    funext j
    rcases j with π | i
    · exact (com_125.Cone.FixedPairDecomposition.projective_residue_weight_smul_1 (w.sys P h_le_1176) (hst _) (hst _) t (h_loc_8693 π) _).symm
    · exact (sum_filtration_increments_smul (w.sys P h_le_1176) (hst _) t (h_loc_1831 _)).symm
  have h_loc_11788 : ∀ v : OnePoint (ZMod (P : ℕ)),
      lo.toNNReal • prime_power_fiber_scaling_finset_sum Finset.univ
        (fun π => projective_residue_weight (w.sys P h_le_1176) n (pri_103 n fun _ => (1 : ℝ≥0)) 0 (E (e.up π)) (E (e.lo π)) v) = prime_power_fiber_scaling_finset_sum Finset.univ
        (fun π => projective_residue_weight (w.sys P h_le_1176) n (pri_103 n fun _ => lo.toNNReal) 0 (E (e.up π)) (E (e.lo π)) v) := by
    intro v
    rw [Ari_102.PrimeLocalAnalysis.smul_finset_sum_character]
    congr 1
    funext π
    have h := com_125.Cone.FixedPairDecomposition.projective_residue_weight_smul_1 (w.sys P h_le_1176) hB1 h_diff lo.toNNReal (h_loc_8693 π) v
    have h1 : lo.toNNReal • (pri_103 n fun _ => (1 : ℝ≥0)) = pri_103 n fun _ => lo.toNNReal := by
      funext j μ
      simp only [com_125.Cone.pri_103, Pi.smul_apply]
      split_ifs <;> simp
    rw [h1, _root_.smul_zero] at h
    exact h.symm
  choose map_partial_sum h_mem_399 hxu using hx
  obtain ⟨ev, exi_115, hxv⟩ := hx₀
  obtain ⟨g, mem_bot_of_is_algebraic, hgl⟩ : ∃ g : Fin (k + 1) → (w.core P).W'.M.F,
      (∀ u : Fin k, g u.castSucc = σ' • (prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
        (fun π => projective_residue_weight (w.sys P h_le_1176) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => sum_filtration_increments (w.sys P h_le_1176) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ map_partial_sum u)) ∧
      g (Fin.last k) = lo.toNNReal • (prime_power_fiber_scaling_finset_sum Finset.univ
        (fun π => projective_residue_weight (w.sys P h_le_1176) n (pri_103 n fun _ => 1) 0 (E (e.up π)) (E (e.lo π)) (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ ev) :=
    ⟨Fin.snoc (α := fun _ => (w.core P).W'.M.F) (fun u => σ' • (prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
        (fun π => projective_residue_weight (w.sys P h_le_1176) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => sum_filtration_increments (w.sys P h_le_1176) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ map_partial_sum u))
      (lo.toNNReal • (prime_power_fiber_scaling_finset_sum Finset.univ
        (fun π => projective_residue_weight (w.sys P h_le_1176) n (pri_103 n fun _ => 1) 0 (E (e.up π)) (E (e.lo π)) (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ ev)), fun u => by simp, by simp⟩
  obtain ⟨zc, bounded_integral_weighted_coeff⟩ : ∃ zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F,
      ∀ u, zc (((filtration_data_of_injective_cast ν v₀ u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = g u := by
    refine ⟨fun t => if h : ∃ u, t = (((filtration_data_of_injective_cast ν v₀ u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) then g h.choose else 0, fun u => ?_⟩
    have h : ∃ u', (((filtration_data_of_injective_cast ν v₀ u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = (((filtration_data_of_injective_cast ν v₀ u' : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := ⟨u, rfl⟩
    have hu : h.choose = u := (hinj (OnePoint.coe_injective h.choose_spec)).symm
    simp only [dif_pos h, hu]
  have h_inj_91 : Function.Injective fun v : Fin k => ((ν v : ℤ) : ZMod (P : ℕ)) := by
    intro a b h
    have : a.castSucc = b.castSucc := hinj (by simpa using h)
    exact Fin.castSucc_injective _ this
  have hv₀ : ∀ u, ((v₀ : ℤ) : ZMod (P : ℕ)) ≠ ((ν u : ℤ) : ZMod (P : ℕ)) := by
    intro u h
    have := hinj (a₁ := Fin.last k) (a₂ := u.castSucc) (by simpa using h)
    exact (Fin.castSucc_lt_last u).ne' this
  have intermediate_field_valuation_condition_holds_3 : ((s : ℤ) : ZMod (P : ℕ)) ≠ ((v₀ : ℤ) : ZMod (P : ℕ)) := by simpa using hs (Fin.last k)
  have h_le_951 : ∀ u, ((s : ℤ) : ZMod (P : ℕ)) ≠ ((ν u : ℤ) : ZMod (P : ℕ)) := fun u => by simpa using hs u.castSucc
  have hC : (Finset.univ.image fun u : Fin (k + 1) => (((filtration_data_of_injective_cast ν v₀ u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) =
      insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Fin.exists_fin_succ',
      marked_embedding_cast_succ, marked_fiber_embedding_last, @eq_comm _ t]
    tauto
  have h_loc_8426 : ∀ u : Fin k, ∃ h_loc_10464 : (w.core P).W'.M.F, admissible_parameter h_loc_10464 ∧
      zc (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
        (fun π => projective_residue_weight (w.sys P h_le_1176) n (σ' • st (e.up π)) (σ' • st (e.lo π)) (E (e.up π)) (E (e.lo π)) (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => sum_filtration_increments (w.sys P h_le_1176) n (σ' • st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ h_loc_10464 := by
    intro u
    refine ⟨σ' • map_partial_sum u, ?_, ?_⟩
    · obtain ⟨I, hI⟩ := h_mem_399 u
      exact ⟨I, ModularMeasures.bounded_and_zero_smul hI σ'⟩
    · have h1 := bounded_integral_weighted_coeff u.castSucc
      rw [marked_embedding_cast_succ, mem_bot_of_is_algebraic, MetricCone.smul_metric_cone_box, height_bound_scaled_monomial] at h1
      exact h1
  have h_exists_148 : ∃ e₀ : (w.core P).W'.M.F, admissible_parameter e₀ ∧
      zc (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = prime_power_fiber_scaling_finset_sum Finset.univ
        (fun π => projective_residue_weight (w.sys P h_le_1176) n (pri_103 n fun _ => lo.toNNReal) 0 (E (e.up π)) (E (e.lo π)) (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ e₀ := by
    refine ⟨lo.toNNReal • ev, ?_, ?_⟩
    · obtain ⟨I, hI⟩ := exi_115
      exact ⟨I, ModularMeasures.bounded_and_zero_smul hI lo.toNNReal⟩
    · have h1 := bounded_integral_weighted_coeff (Fin.last k)
      rw [marked_fiber_embedding_last, hgl, MetricCone.smul_metric_cone_box, h_loc_11788] at h1
      exact h1
  have hsum : ∑ t ∈ insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))), isi_100 (zc t) ≤
      σ' * ∑ u, (isi_100 (x u) + δ₁) + lo * (isi_100 x₀ + δ₂) := by
    rw [← hC]
    refine (Finset.sum_image_le_of_nonneg fun t _ => matrix_norm_nonneg _).trans ?_
    simp only [bounded_integral_weighted_coeff]
    rw [Fin.sum_univ_castSucc, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun u _ => ?_) ?_
    · rw [mem_bot_of_is_algebraic, MetricCone.gauss_valuation_smul]
      refine mul_le_mul_of_nonneg_left ?_ σ'.2
      have h1 := ProjectiveKobayashiChain.cone_norm_le_add_dist ((w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
        (fun π => projective_residue_weight (w.sys P h_le_1176) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => sum_filtration_increments (w.sys P h_le_1176) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ map_partial_sum u)) (x u)
      rw [((w.core P).preserves_pairing_and_invariant _ (map_partial_sum u)).2, dist_comm] at h1
      linarith [hxu u]
    · rw [hgl, MetricCone.gauss_valuation_smul, h_loc_9612]
      refine mul_le_mul_of_nonneg_left ?_ hle_130
      have h1 := ProjectiveKobayashiChain.cone_norm_le_add_dist ((w.core P).exi_102 (prime_power_fiber_scaling_finset_sum Finset.univ
        (fun π => projective_residue_weight (w.sys P h_le_1176) n (pri_103 n fun _ => 1) 0 (E (e.up π)) (E (e.lo π)) (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ ev)) x₀
      rw [((w.core P).preserves_pairing_and_invariant _ ev).2, dist_comm] at h1
      linarith [hxv]
  have h_loc_3445 : 8 * √(n : ℝ) * isi_100 (real_place_factor (P : ℕ) (insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
      zc (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ≤ (P : ℕ) := by
    refine le_trans ?_ h_loc_15676
    exact mul_le_mul_of_nonneg_left ((real_place_factor_le_sum _ zc _).trans hsum) (by positivity)
  have key := PrimeIntegrability.compact_support_weight_estimate w e st n hst h_loc_20923 hle hsupp hlo hlh hhi hs1 P h_le_1176 hLp E hE hk ν
    h_inj_91 σ' h_loc_18522 zc h_loc_8426 v₀ hv₀ h_exists_148 s intermediate_field_valuation_condition_holds_3 h_le_951 hp h_loc_3445
  rw [← hC] at key
  obtain ⟨d, hdc, hdl⟩ : ∃ d : Fin (k + 1) → ℝ, (∀ u : Fin k, d u.castSucc = δ + σ' * δ₁) ∧
      d (Fin.last k) = δ + lo * δ₂ :=
    ⟨Fin.snoc (α := fun _ => ℝ) (fun _ => δ + σ' * δ₁) (δ + lo * δ₂), fun u => by simp, by simp⟩
  have hd : ∀ v, dist (z (projective_residue_tuple P (filtration_data_of_injective_cast ν v₀) v)) ((w.core P).exi_102 (zc (((filtration_data_of_injective_cast ν v₀ v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ≤ d v := by
    intro v
    induction v using Fin.lastCases with
    | last =>
      rw [bounded_integral_weighted_coeff, hgl, Core.map_nnreal_smul, hdl]
      refine (dist_triangle _ (lo.toNNReal • x₀) _).trans ?_
      rw [MetricCone.dist_smul_smul, h_loc_9612]
      exact add_le_add hz₀ (mul_le_mul_of_nonneg_left hxv hle_130)
    | cast u =>
      rw [bounded_integral_weighted_coeff, mem_bot_of_is_algebraic, Core.map_nnreal_smul, hdc]
      refine (dist_triangle _ (σ' • x u) _).trans ?_
      rw [MetricCone.dist_smul_smul]
      exact add_le_add (hz u) (mul_le_mul_of_nonneg_left (hxu u) σ'.2)
  have h_loc_3471 := real_place_pairing_lower_bound_2 w P (filtration_data_of_injective_cast ν v₀) s zc _ key z d hd y hy
  have h_loc_1273 : ∑ v, d v = (k + 1) * δ + k * σ' * δ₁ + lo * δ₂ := by
    rw [Fin.sum_univ_castSucc, hdl]
    have h1 : ∑ u : Fin k, d u.castSucc = ∑ _u : Fin k, (δ + σ' * δ₁) := Finset.sum_congr rfl fun u _ => hdc u
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h_loc_1273, hC] at h_loc_3471
  have h_le_5740 : 0 ≤ δ₃ := dist_nonneg.trans hy
  have hm := mul_le_mul_of_nonneg_left hsum h_le_5740
  linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasureEstimates_5
