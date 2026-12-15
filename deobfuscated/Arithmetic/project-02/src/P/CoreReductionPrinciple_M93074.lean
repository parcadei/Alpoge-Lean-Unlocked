import P.ModelLiftingPrinciples_M30599
import P.ValueSmulOfWeightedHomogeneous_M70310
import P.ValueDerivationAdd_M25901

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance

open w_arith.PolynomialLinearAlgebra_1 w_arith.PolynomialLinearAlgebra_1.Genus_1 w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility
open NumberFieldHeightOne SubmoduleAbsoluteValue

theorem core_reduction_principle : abstract_assumption := by
  intro finite_condition_of_radial_contraction finite_valuation_data h_arg_9409 F _ _ g n A χ hg hA hχ
  obtain ⟨C, Φ, h_loc_14091, hCe, h_le_1542, h_loc_18780, hΦ, hCA, -⟩ := finite_condition_of_radial_contraction.cells.natural_index_condition_1 F g A hg hA
  let κ : C.ring →ₐ[F] A := AlgHom.codRestrict ((Φ.symm : F⸨X⸩ →ₐ[F] F⸨X⸩).comp C.ring.val) A (fun x => by
    have hx : (x : F⸨X⸩) ∈ A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) := by rw [hCA]; exact x.2
    obtain ⟨a, ha, hax⟩ := Subalgebra.mem_map.1 hx
    change Φ.symm x ∈ A
    rw [← hax]
    simpa using ha)
  have h_loc_11534 : ∀ a : A, Φ a.1 ∈ C.ring := fun a => by
    rw [← hCA]
    exact Subalgebra.mem_map.2 ⟨a.1, a.2, rfl⟩
  have hκ : ∀ a : A, κ ⟨Φ a.1, h_loc_11534 a⟩ = a := fun a => Subtype.ext (by simp [κ])
  choose p hp h_loc_17970 using fun i => (finite_valuation_data F g C h_loc_14091).1 ((χ i).comp κ)
  have h_loc_8434 : ∀ i (a : A), χ i a = value_1 (p i) (Φ a) := fun i a => by
    rw [← h_loc_17970 i ⟨Φ a.1, h_loc_11534 a⟩, AlgHom.comp_apply, hκ]
  have h_inj_65 : Function.Injective p := by
    intro i j hij
    refine hχ (AlgHom.ext fun a => ?_)
    rw [h_loc_8434, h_loc_8434, hij]
  refine ⟨⟨C, p⟩, ⟨⟨h_loc_14091, hCe, h_le_1542, rfl⟩, h_loc_14091, hp⟩, ?_, fun w hw => ?_, ?_⟩
  · intro L _ _ ρ
    refine ⟨fun _ => ⟨(h_loc_18780 L ρ).1 ⟨(), by simp⟩, fun i j hij => h_inj_65 ?_⟩, fun _ => ⟨(), by simp⟩⟩
    funext k
    exact ρ.injective (congrFun hij k)
  · exact height_bound_of_pair_decomposition finite_condition_of_radial_contraction finite_valuation_data χ hg hA C Φ h_loc_14091 hΦ hCA p hp h_loc_8434 w hw
  · intro E _ _ D Ψ μ v hD hiso hμ hb
    exact gap_basis_unit_multiplier_bound finite_condition_of_radial_contraction finite_valuation_data χ C Φ h_loc_14091 hΦ hCA p hp h_loc_8434 D Ψ μ v hD hiso hμ hb

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance
