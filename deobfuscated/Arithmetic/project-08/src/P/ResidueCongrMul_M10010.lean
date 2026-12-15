module
public import P.ExistsPlaceOverSpecialization_M33301

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Polynomial w_arith.V Corollaries_1.Curves_1

namespace exists_regular_specialization

variable {k F K' : Type} [Field k] [Field F] [Field K'] [Algebra F K']

def extend_field_point (z : FieldValuedPoint k F) : FieldValuedPoint k K' := ⟨z.A, (algebraMap F K').comp z.φ⟩

theorem specialize_scalar (z : FieldValuedPoint k F) (c : k) :
    (extend_field_point (K' := K') z).val c = algebraMap F K' (z.val c) := by
  unfold extend_field_point FieldValuedPoint.val
  split_ifs <;> simp_all

theorem val_100 {K L : Type} [Field K] [Field L] (z : FieldValuedPoint K L) : z.val 1 = 1 := by
  simp only [FieldValuedPoint.val, z.A.one_mem, ↓reduceDIte]
  exact z.φ.map_one

theorem residue_congr_mul {K L : Type} [Field K] [Field L] (z : FieldValuedPoint K L) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  simp only [FieldValuedPoint.val, z.A.mul_mem ha hb, ha, hb, ↓reduceDIte, ← map_mul]
  rfl

theorem map_polynomial_at_field_point (z : FieldValuedPoint k F) (B : k[X]) :
    map_polynomial_at_point (extend_field_point (K' := K') z) B = (map_polynomial_at_point z B).map (algebraMap F K') := by
  simp [map_polynomial_at_point, Polynomial.map_sum, specialize_scalar]

theorem specialization_eval (z : FieldValuedPoint k F) (G : k[X][X]) (t' y' : K') :
    (spec (extend_field_point (K' := K') z) G).evalEval t' y' =
      (spec z G).eval₂ (aeval t' : F[X] →ₐ[F] K').toRingHom y' := by
  simp [spec, evalEval_finsetSum, eval₂_finsetSum, map_polynomial_at_field_point, evalEval, eval_map_algebraMap]

theorem map_monic_at_point_ne_zero (z : FieldValuedPoint k F) {B : k[X]} (hB : B.Monic) : map_polynomial_at_point z B ≠ 0 := by
  intro h
  have hc := congrArg (fun p => p.coeff B.natDegree) h
  have hmem : B.natDegree ∈ B.support := by
    rw [mem_support_iff, hB.coeff_natDegree]
    exact one_ne_zero
  simp [map_polynomial_at_point, coeff_monomial, hmem, hB.coeff_natDegree, val_100] at hc

theorem derivation_on_generated_extension (t' x c : K')
    (h : ∀ D' : Derivation ℤ K' K', (∀ a : F, D' (algebraMap F K' a) = 0) → D' x = c * D' t') :
    KaehlerDifferential.D F K' x = c • KaehlerDifferential.D F K' t' := by
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff K' _).mp fun φ => ?_
  have hD := h ((φ.compDer (KaehlerDifferential.D F K')).restrictScalars ℤ) fun a => by simp
  simpa [sub_eq_zero] using hD

end exists_regular_specialization

open exists_regular_specialization in
theorem exists_regular_specialization_of_hypotheses : exists_regular_specialization := by
  intro hcover exists_square_parameter_configuration k K _ _ _ _ G t y 𝓑 hK hG h_arg_2005 eval2_smul_of_is_homogeneous Γ''
  subst h_arg_2005
  classical
  obtain ⟨Ξ, h_loc_18173, S, N, h_loc_23822, hcov⟩ := hcover k K 𝓑.D 𝓑.t hK 𝓑.derivation_eq 𝓑.sta_100 𝓑.s eval2_smul_of_is_homogeneous
  let h_loc_8668 : Finset K := Γ'' ∪ h_loc_18173 ∪ Ξ ∪ Ξ.image 𝓑.D ∪ (Finset.univ ×ˢ Ξ).image fun p => 𝓑.s p.1 / 𝓑.D p.2
  obtain ⟨Γ₀, B, hB, -, hst⟩ := exists_square_parameter_configuration k K G 𝓑.t y 𝓑.D hG h_loc_8668
  refine ⟨Γ₀ ∪ S, fun F _ _ z hz K' _ _ t' y' orbit_height => ?_⟩
  have hz₀ : point_preserves_bounded_nonvanishing (extend_field_point (K' := K') z) Γ₀ := ⟨fun g hg => hz.1 g (Finset.mem_union_left _ hg), hz.2⟩
  have scaled_root_bound : (spec (extend_field_point (K' := K') z) G).evalEval t' y' = 0 := by
    rw [specialization_eval]
    exact orbit_height.root
  have hB' : (map_polynomial_at_point (extend_field_point (K' := K') z) B).eval t' ≠ 0 := by
    rw [map_polynomial_at_field_point, eval_map_algebraMap]
    exact fun h => orbit_height.transcendental ⟨_, map_monic_at_point_ne_zero z hB, h⟩
  obtain ⟨w, hw, over_object, hwt, hwy, hchain⟩ := hst K' (extend_field_point z) hz₀ t' y' scaled_root_bound hB'
  have hmem : ∀ g ∈ h_loc_8668, g ∈ w.A := hw.1
  have hd : ∀ g ∈ h_loc_8668, KaehlerDifferential.D F K' (w.val g) = w.val (𝓑.D g) • KaehlerDifferential.D F K' t' :=
    fun g hg => derivation_on_generated_extension t' _ _ fun D' hD' =>
      hchain D' 𝓑.derivation_eq (fun c => by rw [specialize_scalar]; exact hD' _) g hg
  refine ⟨w, ⟨fun g hg => hmem g (by simp [h_loc_8668, hg]), hw.2⟩, fun c hc => ?_, hwt, hwy, fun a => ?_⟩
  · obtain ⟨h₁, h₂⟩ := over_object c hc
    exact ⟨h₁, h₂.trans (specialize_scalar z c)⟩
  · refine Submodule.mem_iInf _ |>.mpr fun O => Submodule.mem_iInf _ |>.mpr fun hO => ?_
    have hS : ∀ c ∈ S, w.val (algebraMap k K c) ∈ O := fun c hc => by
      rw [(over_object c (hz.1 c (Finset.mem_union_right _ hc))).2, specialize_scalar]
      exact hO _
    obtain ⟨u, hu, com_102, finite_family_of_valuation_bound, -⟩ := (hcov K' w fun g hg => hmem g (by simp [h_loc_8668, hg])).2 O hS
    refine Submodule.subset_span ⟨w.val (𝓑.s a / 𝓑.D u), finite_family_of_valuation_bound a, w.val u, (O.valuation_le_one_iff _).mp com_102.le, ?_⟩
    have h₁ : 𝓑.s a / 𝓑.D u ∈ w.A := hmem _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(a, u), Finset.mem_product.mpr ⟨Finset.mem_univ a, hu⟩, rfl⟩))
    have h₂ : 𝓑.D u ∈ w.A := hmem _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)))
    have h₃ : w.val (𝓑.s a / 𝓑.D u) * w.val (𝓑.D u) = w.val (𝓑.s a) := by
      rw [← residue_congr_mul w h₁ h₂, div_mul_cancel₀ _ (h_loc_23822 u hu)]
    have h₄ := hd u (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hu)))
    rw [h₄, smul_smul, h₃]

end w_arith.tower_pairing_criterion
