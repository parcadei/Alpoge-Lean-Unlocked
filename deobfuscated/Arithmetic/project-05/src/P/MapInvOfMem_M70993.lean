module
public import P.ExistsChartForParameterFiber_M33429
public import P.DerivationMvPolynomialAeval_M61376
import P.AevalSmulOfHomogeneous_M19194
import P.ResidueCongrMul_M43385

@[expose] public section

namespace Corollaries_1.GeneratedCotangent_1
open MvPolynomial

namespace PointedFieldExtension
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : PointedFieldExtension k r)

theorem coordinate_ne_zero_3 : Z.ξ ≠ 0 := fun h => one_ne_zero (Z.one.symm.trans (congrFun h Z.o))

theorem field_valued_point_coordinate_condition.mono {G G' : Finset Z.K} (hG : G ⊆ G') {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} {φ : w_arith.V.FieldValuedPoint Z.K F} (hz : Z.field_valued_point_coordinate_condition G' z φ) : Z.field_valued_point_coordinate_condition G z φ :=
  ⟨hz.1, fun g hg => hz.2.1 g (hG hg), hz.2.2.1, hz.2.2.2⟩

theorem field_valued_point_coordinate_condition.map_inv_of_mem {G : Finset Z.K} {F : Type} [Field F] [Algebra k F] {z : Fin (r + 1) → F}
    {φ : w_arith.V.FieldValuedPoint Z.K F} (hz : Z.field_valued_point_coordinate_condition G z φ) {u : Z.K} (hu : u ∈ G) (hu' : u⁻¹ ∈ G)
    (h0 : u ≠ 0) : φ.val u ≠ 0 ∧ φ.val u⁻¹ = (φ.val u)⁻¹ := by
  have h1 := φ.residue_congr_mul (hz.2.1 u hu) (hz.2.1 _ hu')
  rw [mul_inv_cancel₀ h0, φ.val_100] at h1
  exact ⟨left_ne_zero_of_mul_eq_one h1.symm, eq_inv_of_mul_eq_one_right h1.symm⟩

theorem exists_chart_fraction (b : Fin (r + 1)) (hb : Z.ξ b ≠ 0) (x : Z.K) :
    ∃ p ∈ Z.exists_chart_for_parameter_fiber b, ∃ q ∈ Z.exists_chart_for_parameter_fiber b, x = p / q := by
  have htop : IntermediateField.adjoin k (Set.range fun l => Z.ξ l / Z.ξ b) = ⊤ := by
    rw [eq_top_iff, ← Z.adjoin, IntermediateField.adjoin_le_iff]
    rintro _ ⟨l, rfl⟩
    have hl : Z.ξ l = (Z.ξ l / Z.ξ b) / (Z.ξ Z.o / Z.ξ b) := by
      rw [Z.one]
      field_simp
    rw [hl]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨Z.o, rfl⟩)
  have hx : x ∈ IntermediateField.adjoin k (Set.range fun l => Z.ξ l / Z.ξ b) := by
    rw [htop]
    exact IntermediateField.mem_top
  exact IntermediateField.mem_adjoin_iff_div.mp hx

theorem normalized_aeval_mem_chart (s : MvPolynomial (Fin (r + 1)) k) {e : ℕ} (hs : s.IsHomogeneous e)
    (b : Fin (r + 1)) (hb : Z.ξ b ≠ 0) :
    aeval Z.ξ s / Z.ξ b ^ e = aeval (fun l => Z.ξ l / Z.ξ b) s ∧
      aeval Z.ξ s / Z.ξ b ^ e ∈ Z.exists_chart_for_parameter_fiber b := by
  have h : aeval Z.ξ s / Z.ξ b ^ e = aeval (fun l => Z.ξ l / Z.ξ b) s := by
    rw [div_eq_iff (pow_ne_zero _ hb), mul_comm, ← hs.aeval_smul_of_homogeneous]
    rw [show (fun i => Z.ξ b * (Z.ξ i / Z.ξ b)) = Z.ξ from funext fun i => by field_simp]
  refine ⟨h, ?_⟩
  rw [h, PointedFieldExtension.exists_chart_for_parameter_fiber, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

theorem fg_top_of_polynomial_reconstruction : (⊤ : IntermediateField ℚ Z.K).FG := by
  have : Algebra.EssFiniteType k Z.K := IntermediateField.fg_top_iff.mp
    (Z.adjoin ▸ IntermediateField.fg_adjoin_of_finite (Set.finite_range _))
  exact IntermediateField.fg_top_iff.mpr (Algebra.EssFiniteType.comp ℚ k Z.K)

theorem is_algebraic_of_dimension_zero (hn : Z.n = 0) (x : Z.K) : IsAlgebraic ℚ x := by
  obtain ⟨m, b, hb⟩ := exists_dual_coordinate_derivations (K := Z.K) Z.fg_top_of_polynomial_reconstruction
  have h1 := Module.finrank_eq_card_basis b
  have h2 := Module.finrank_eq_card_basis Z.D
  simp only [Fintype.card_fin] at h1 h2
  have := hb (by omega)
  exact Algebra.IsAlgebraic.isAlgebraic x

end PointedFieldExtension

end Corollaries_1.GeneratedCotangent_1
