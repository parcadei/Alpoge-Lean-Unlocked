import P.ReductionAndAtlasHypotheses_M18148
import P.ExistsValuationExtensionAdjoin_M46928

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1
open Set SmoothHypersurfaces_1

theorem intermediate_valuation_of_matrix_bound : ReductionAndAtlasHypotheses → valuation_mem_of_independent_linear_combination → intermediate_valuation_compatibility_1 → subalgebra_derivation_criterion → valuation_restriction_condition_7 := by
  intro _ complex_of_rooted_direction_system cont_diff_at_smul_fderiv_apply scaled_matrix_product_expansion k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ hk σ J J' H _ _ _ κ _ u u' θ ϑ ν G G' P M a b B hp hs hB hf h0
  obtain ⟨L, _, _, j, δ', hb', hj, hd, top, nm, ga⟩ := complex_of_rooted_direction_system k E p _ δ₀ hb
  let A' : Subalgebra ℂ L := Algebra.adjoin ℂ (range fun i => j (y i))
  have io : ∀ x ∈ A, j x ∈ A' := fun x hx => IntermediateFieldData.lie_comparison_of_sequence_inclusion j hj (fun i => (y i : E)) x (hr.gen.le hx)
  let eval_to_adjoin : A →+* A' := (j.comp (A.val : A →+* E)).codRestrict A' fun x => io x x.2
  have valuation_specialization_of_integral_generator : ∀ c, ∀ x ∈ A', δ' c x ∈ A' := fun c => IntermediateFieldData.completion_limit_of_lie_relations (δ' c) (by
    rintro _ ⟨i, rfl⟩
    exact (hd c _).symm ▸ io _ (hr.keep c _ (y i).2))
  let h_loc_18182 : Fin p → Derivation ℂ A' A' := fun c => IntermediateFieldData.restrict_derivation_2 A' (δ' c) (valuation_specialization_of_integral_generator c)
  have _i := hr.exists_valuation_extension_adjoin
  have hr' : DifferentialAffineModel (fun i => (eval_to_adjoin (τ i) : L)) δ' (fun i => (eval_to_adjoin (y i) : L)) A' :=
    ⟨rfl, IntermediateFieldData.exists_valuation_extension_adjoin j A _ io top, by
      rintro _ ⟨i, rfl⟩
      obtain ⟨l, hl⟩ := hr.mem ⟨i, rfl⟩
      exact ⟨l, congrArg j hl⟩, valuation_specialization_of_integral_generator⟩
  let res : (A' →ₐ[ℂ] ℂ) → A →ₐ[k] ℂ := fun φ => ⟨(φ : A' →+* ℂ).comp eval_to_adjoin, fun c =>
    (congrArg φ (Subtype.ext (hj c) : eval_to_adjoin (algebraMap k A c) = algebraMap ℂ A' (algebraMap k ℂ c))).trans (φ.commutes _)⟩
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := cont_diff_at_smul_fderiv_apply k ℂ A A' J J' σ p u u' θ ϑ ν eval_to_adjoin δ h_loc_18182 G G' P res (fun _ _ => rfl)
    (fun c x => Subtype.ext ((hd c x).trans (congrArg j (hδ c x).symm))) hs
  obtain ⟨h₀, hM, hu⟩ := h0
  obtain ⟨n, π', hπ, hO⟩ := scaled_matrix_product_expansion L p m A' (fun i => eval_to_adjoin (τ i)) δ' h_loc_18182 (fun i => eval_to_adjoin (y i)) hb' hr' (fun _ _ => rfl) σ J J' H κ u u' θ ϑ ν
    (eval_eq_zero_of_aeval_eq_zero_of_indep eval_to_adjoin G) (eval_eq_zero_of_aeval_eq_zero_of_indep eval_to_adjoin G') (P.eval_eq_zero_of_aeval_eq_zero_of_indep eval_to_adjoin) (fun h => (M h).map eval_to_adjoin) (fun h => eval_to_adjoin ∘ a h) (fun h => eval_to_adjoin (b h)) B hp s1
    (fun φ => by rw [s2]; exact hB (res φ)) (fun h => mul_vec_eq_zero_of_det_ne_zero _ _ _ _ (hf h))
    ⟨h₀, by rw [hM]; exact Matrix.map_one _ (map_zero _) (map_one _), hu.map eval_to_adjoin⟩
  have on : ∀ i, ((tendsto_of_flat_valuation_transfer (fun i => eval_to_adjoin (τ i)) i : A') : L) = j (tendsto_of_flat_valuation_transfer τ i : A) := fun i => by
    refine Fin.cases ?_ (fun _ => rfl) i
    exact (map_one j).symm
  have sp : ∀ I, π' I ∈ Submodule.span ℂ (range j) := fun I => nm _ fun O ho hs => by
    have exi_122 : (b h₀ : E) ≠ 0 := (hu.map (A.val : A →+* E)).ne_zero
    have h1 := hO O ho h₀ (fun β => hs ⟨_, rfl⟩) ((IntermediateFieldData.valuation_le_of_mul_mem O).2
      ⟨(map_ne_zero j).2 exi_122, hs ⟨_, rfl⟩, hs ⟨(b h₀ : E)⁻¹, map_inv₀ j _⟩⟩) 0 I
    have e : (fun (t : Fin n) c => (((M h₀).map eval_to_adjoin (I t) c : A') : L)) = fun t c => if I t = c then (1 : L) else 0 := by
      funext t c
      rw [hM, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_apply]
      split_ifs <;> rfl
    have h2 : (1 : L) * sum_bilinear_columns_mul_transpose π' (fun (t : Fin n) c => (((M h₀).map eval_to_adjoin (I t) c : A') : L)) ∈ O := h1
    rw [one_mul, e, sum_bilinear_columns_mul_transpose, IntermediateFieldData.sum_kronecker_product] at h2
    exact h2
  obtain ⟨q, c, x, hc, hx⟩ := IntermediateFieldData.exists_dual_tangent_expansion j hj π' sp
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    by_contra n
    refine hπ (funext fun I => (hx I).trans (Finset.sum_eq_zero fun l _ => ?_))
    rw [not_not.1 (not_exists.1 n l), Pi.zero_apply, map_zero, smul_zero]
  refine ⟨n, x l, hl, fun O ho h ha wed_100 i I => ?_⟩
  obtain ⟨O', ho', cm, integral_and_residue_independent⟩ := ga O ho
  have up : ∀ z ∈ O, j z ∈ O' := fun z hz => ValuationSubring.mem_comap.1 (cm.symm ▸ hz)
  obtain ⟨v0, v1, v2⟩ := (IntermediateFieldData.valuation_le_of_mul_mem O).1 wed_100
  have h1 := hO O' ho' h (fun β => up _ (ha β)) ((IntermediateFieldData.valuation_le_of_mul_mem O').2
    ⟨(map_ne_zero j).2 v0, up _ v1, (map_inv₀ j (b h : E)) ▸ up _ v2⟩) i I
  refine integral_and_residue_independent q c (fun l => (tendsto_of_flat_valuation_transfer τ i : A) * sum_bilinear_columns_mul_transpose (x l) fun t c => (M h (I t) c : E)) hc ?_ l
  rw [on, show π' = _ from funext hx] at h1
  exact IntermediateFieldData.sum_smul_mul_prod_distrib j c x (tendsto_of_flat_valuation_transfer τ i : A) (fun t c => (M h (I t) c : E)) ▸ h1

end ProjectiveVarieties_1
