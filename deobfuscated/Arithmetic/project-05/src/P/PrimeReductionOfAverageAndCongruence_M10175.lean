import P.AdmissiblePairOfWeightNonpos_M74285

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

namespace prime_reduction_condition

theorem exists_independent_siegel_extension {N n : ℕ} [NeZero N] {Δ : Type} {E : characteristic_locus → Fin n → ZMod N} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E)
    (hi : Indep E Z) : ∃ E' : characteristic_locus → Fin (n + 1) → ZMod N, siegel_uniformization_1 E' ∧ Indep E' Z ∧
      ∀ ω (a : Fin n), E' ω a.castSucc = E ω a := by
  obtain ⟨F, hF, hFi⟩ := exists_independent_subset_rank_bound (ZMod N) (hE.1.exi_114 hi.2.1)
  have hFE : Indep F E := hFi.mono (FiniteMeasureModels.random_variable_relation_refl F) (FiniteMeasureModels.observable_relation_prime_power_zero_one E Z)
  have hu : siegel_uniformization_1 (exi_114 E F) := uniform_pair_iff.2 ⟨hE, hF, hFE.symm⟩
  have hEF : Indep (exi_114 E F) Z := (hFi.indep_pair_reassoc hi).1.mono
    (fun ω ω' h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) (FiniteMeasureModels.random_variable_relation_refl Z)
  let e : (Fin n → ZMod N) × ZMod N ≃ (Fin (n + 1) → ZMod N) :=
    { toFun := fun x => Fin.snoc (α := fun _ => ZMod N) x.1 x.2
      invFun := fun f => (Fin.init f, f (Fin.last n))
      left_inv := fun x => by simp
      right_inv := fun f => by simp }
  refine ⟨fun ω => e (exi_114 E F ω), FiniteMeasureModels.siegel_uniformization_comp_equiv hu e,
    hEF.mono (fun ω ω' h => congrArg e h) (FiniteMeasureModels.random_variable_relation_refl Z), fun ω a => ?_⟩
  simp [e, exi_114]

end prime_reduction_condition

theorem prime_reduction_of_average_and_congruence (h_arg_4353 : residue_average_dist_bound) (h_arg_2013 : admissible_pair_prime_congruence_condition) : prime_reduction_condition := by
  intro p _ _ W _ n k l θ R t J η δ D L q _ c I u i v hN hP hq rat_norm_inv_two_le_one hη hI hu hA hk hlk wed_100 hinj
  have hsub : (c.box i).I ⊆ I := by
    intro x hx
    simp only [Box.I, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [(c.level_seven_fiber_relations i).1]
      exact hI i (by omega)
    · rw [(c.level_seven_fiber_relations i).2]
      exact hI (i + 1) (by omega)
  have label : ∀ a, bou_100 (fin_110 I) ((c.box i).g (v a) • u) := fun a =>
    (hu.smul _).mono fun ω ω' e => ((((c.box i).exists_polynomial_lift_with_support (v a)).mono hsub).exi_104).2 ω ω' e
  have h_loc_21733 : Function.Injective fun a => ((v a : ℤ) : ZMod p) := fun a b h => hinj (by simpa using h)
  have h_le_8713 : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    h_loc_21733 ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa only [map_intCast] using h))
  refine ⟨bounded_and_zero_smul (bounded_interpolate_at_int h_le_8713 label 0) _, fun E hE hi => ?_⟩
  obtain ⟨E', hle_121, hi', h_arg_1529⟩ := prime_reduction_condition.exists_independent_siegel_extension hE hi
  have hf : observable_relation (fun ω (a : Fin (n + 1)) => derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound (c.X a)) ω) (fin_110 I) := fun ω ω' e => funext fun a => by
    have h := congrFun e ⟨c.name a, hI a (Nat.lt_succ_iff.1 a.2)⟩
    simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound, ProjectiveKobayashiChain.X, exists_geometric_bound_of_generators, fin_110] at h ⊢
    rw [h]
  have h_loc_129 : siegel_uniformization_1 (fun ω a => E' ω a + derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound (c.X a)) ω) := (ModularMeasure_3.shift hle_121 hi' hf).1
  have hi'' : Indep (fun ω a => E' ω a + derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound (c.X a)) ω) (fin_110 I) := (ModularMeasure_3.shift hle_121 hi' hf).2
  have s0 : admissible_pair_of_weight_nonpos E' i 0 = E := by
    funext ω a
    simp [admissible_pair_of_weight_nonpos, h_arg_1529]
  have h_loc_22890 : admissible_pair_of_weight_nonpos (fun ω a => E' ω a + derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound (c.X a)) ω) i 0 =
      fun ω a => E ω a + derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound (c.X a)) ω := by
    funext ω a
    simp [admissible_pair_of_weight_nonpos, h_arg_1529]
  have ht : 0 < t := by linarith [hN.exists_uniform_residue_bound.2.1]
  have one := h_arg_4353 L (c := fun a => (v a : ℤ)) (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    h_loc_21733 hle_121 hi' label
  have two := h_arg_4353 L (c := fun a => (v a : ℤ)) (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    h_loc_21733 h_loc_129 hi'' label
  rw [s0] at one
  rw [h_loc_22890] at two
  have exists_eval_growth_lipschitz := dist_interpolate_int_le_sum p h_le_8713
    (fun a => truncated_geometric_transform L n (admissible_pair_of_weight_nonpos (fun ω a => E' ω a + derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound (c.X a)) ω) i (v a)) ⊞₂ (c.box i).g (v a) • u)
    (fun a => truncated_geometric_transform L n (admissible_pair_of_weight_nonpos E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0
  have sum := Finset.sum_le_card_nsmul Finset.univ _ (δ + 1 / 2) fun a _ =>
    h_arg_2013 L c i (v a) hN hP hq rat_norm_inv_two_le_one hI hu hA (wed_100 a) hle_121 hi'
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have mid : dist ((k : ℝ≥0)⁻¹ • int_109 p (fun a => (v a : ℤ)) (fun a =>
        truncated_geometric_transform L n (admissible_pair_of_weight_nonpos (fun ω a => E' ω a + derivation_residue_set (p ^ n) (exists_uniform_adjoint_residual_bound (c.X a)) ω) i (v a)) ⊞₂ (c.box i).g (v a) • u) 0)
      ((k : ℝ≥0)⁻¹ • int_109 p (fun a => (v a : ℤ)) (fun a =>
        truncated_geometric_transform L n (admissible_pair_of_weight_nonpos E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0) ≤ δ + 1 / 2 := by
    rw [MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ matrix_comparison_of_local_data]
    exact exists_eval_growth_lipschitz.trans sum
  have h2t : 2 / t ≤ 1 / 2 := by
    rw [div_le_div_iff₀ ht (by norm_num)]
    linarith [hN.exists_uniform_residue_bound.2.1]
  calc _ ≤ _ := dist_triangle4 _ _ _ _
    _ ≤ 2 / t + (δ + 1 / 2) + 2 / t := add_le_add (add_le_add (by rw [dist_comm]; exact two) mid) one
    _ ≤ δ + 2 := by linarith

end w_arith.E.PrimePowerResidues
