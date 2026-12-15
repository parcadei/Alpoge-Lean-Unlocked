import P.AffineRelationSystem_M41489
import P.GOfLefschetzAndSymmetricOperators_M56709
import P.TendstoOfFlatValuationTransfer_M05644
import P.ScalarTowerPolynomialComparison_M07005
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.P
end ValuedPolynomialAlgebra.P
namespace AlgebraicCoordinates.P
open ValuedPolynomialAlgebra ValuedPolynomialAlgebra.P
variable [lie_coordinate_transform]
open MvPolynomial ValuedFieldExtensions_6 E291425 ValuedFieldExtensions_3 ArithmeticPolynomials_5 w_arith.V.EffectiveForm_1 Sum
open Fintype (card)

theorem LocalPolynomialBounds.finite_condition_of_prime_ideal {σ τ K : Type} [CommRing K] {e e' : ℕ} {t : σ → K} {t' : τ → K} (g : τ → σ) (s : g.Surjective) (l : e ≤ e')
    (h : ∀ a, t' a = t (g a)) : Exceptional_1 e t → Exceptional_1 e' t' := fun ⟨H, a, b, c⟩ =>
  ⟨rename (Function.surjInv s) H, (map_ne_zero_iff _ (rename_injective _ (Function.injective_surjInv s))).2 a,
    (block_diagonal_adjoint τ τ e e' _ 0).1 l ((block_diagonal_adjoint σ τ e 0 H 0).2.2.2.2.2.2.2.2.2.1 b _), by
      rw [aeval_rename, ← c]
      exact congrArg (aeval · H) (_root_.funext fun i => (h _).trans (congrArg t (Function.surjInv_eq s i)))⟩
theorem LocalPolynomialBounds.cont_diff_at_smul_fderiv_apply {M κ δ l : ℕ} {D : OrthogonalMatrixSplitting M κ δ} {z : number_field_coordinates M} (h : z ∈ D.P l) {c : matrix_index_space} (n : (c : base_field) ≠ 0) : (c : base_field) • z ∈ D.P l :=
  ⟨smul_ne_zero n h.1, ValuedFieldExtensions_3.coordinate_valuation_1.ideal_le_annihilator_smul D.hom h.2.1 _, fun j => (h.2.2.1 j).elim fun q e => ⟨c * q, by rw [Pi.smul_apply, e]; rfl⟩, D.even_height_inequalities_smul n h.2.2.2⟩
attribute [local irreducible] T in
theorem product_unit_factor_mem : polynomial_pair_relation := fun M κ δ k j G U D R _ _ e le => by
  refine ⟨⟨Fin.elim0, Fin.elim0, (·.elim0), mt (LocalPolynomialBounds.finite_condition_of_prime_ideal inl (by rintro (a | p); exacts [⟨a, rfl⟩, p.1.elim0]) le fun _ => rfl) R.gen⟩,
    fun l x ⟨c, y, hy, ne⟩ => ?_⟩
  have bracket_quadratic_form_le := Fintype.card_le_of_embedding R.S
  have definable_formula_exists_arrays := Fintype.card_le_of_embedding R.e
  have eva_104 := R.le
  simp only [Fintype.card_fin, add_le_add_iff_right] at bracket_quadratic_form_le definable_formula_exists_arrays
  have definable_exists_finite_coefficient_data := Nat.mul_le_mul_left l definable_formula_exists_arrays
  obtain ⟨Γ, d, symmetric_shear_conjugation, g1, g2, lift_compatibility_of_intertwining⟩ := not_not.1 (mt (B.PolynomialElimination_1.tendsto_of_flat_valuation_transfer (ν := κ) (Y := {x | ¬ _}) B.PolynomialElimination_1.scalar_tower_polynomial_comparison ne (k := e + k + (l + 1) * M) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, add_mul]; omega)) fun ⟨x, m, h⟩ => m h)
  obtain ⟨def_101, d', ist_100, matrix_criterion_of_valuation_reduction⟩ := R.off
  refine ⟨R.Δ * rename R.e (map (algebraMap matrix_index_space base_field) Γ), ⟨fun m => (D.prime.mem_or_mem m).elim def_101 fun m =>
    symmetric_shear_conjugation ((map_eq_zero_iff _ (map_injective _ (RingHom.injective _))).1 (R.ind _ m)), d' + d,
      flat_local_transfer_1 1 12 ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 12)).add (.measure_singleton_eq_zero g2)), matrix_criterion_of_valuation_reduction.mul (g1.map _).rename_isHomogeneous⟩, fun z m n => ?_⟩
  choose r hr using m.2.2.1
  obtain rfl : z = algebraMap matrix_index_space base_field ∘ r := _root_.funext hr
  rw [map_mul, mul_ne_zero_iff, eval_rename, Function.comp_assoc, ← map_eval, map_ne_zero (algebraMap matrix_index_space base_field)] at n
  obtain ⟨tendsto_inv_pow_at_top_zero, ex⟩ := not_not.1 fun m => lift_compatibility_of_intertwining (r ∘ R.e) m n.2
  replace tendsto_inv_pow_at_top_zero : r (R.e 0) ≠ 0 := tendsto_inv_pow_at_top_zero
  have i0 : (((r (R.e 0))⁻¹ : matrix_index_space) : base_field) ≠ 0 := (map_ne_zero (algebraMap matrix_index_space base_field)).2 (inv_ne_zero tendsto_inv_pow_at_top_zero)
  have e1 : (fun l => ((r l / r (R.e 0) : matrix_index_space) : base_field)) = (((r (R.e 0))⁻¹ : matrix_index_space) : base_field) • (algebraMap matrix_index_space base_field ∘ r) :=
    _root_.funext fun l => congrArg Subtype.val (div_eq_inv_mul _ _)
  refine ⟨Fin.snoc c (r (R.e 0)), Fin.snoc y fun l => r l / r (R.e 0), fun i => ?_, mt (LocalPolynomialBounds.finite_condition_of_prime_ideal
    (Sum.elim (fun a => inr (.last l, a)) (Sum.map id fun p => (p.1.castSucc, p.2))) ?_ le_rfl ?_) ex⟩
  · induction i using Fin.lastCases with
    | cast i => simpa only [Fin.snoc_castSucc] using hy i
    | last =>
      simp only [Fin.snoc_last, e1]
      exact ⟨(map_ne_zero (algebraMap matrix_index_space base_field)).2 tendsto_inv_pow_at_top_zero, (smul_inv_smul₀ ((map_ne_zero (algebraMap matrix_index_space base_field)).2 tendsto_inv_pow_at_top_zero) _).symm, LocalPolynomialBounds.cont_diff_at_smul_fderiv_apply m i0,
        div_self tendsto_inv_pow_at_top_zero, (B.PolynomialElimination_1.ev_algebra_map_mul matrix_criterion_of_valuation_reduction _ _).trans_ne (mul_ne_zero (pow_ne_zero _ i0) n.1)⟩
  · rintro (a | ⟨i, a⟩)
    · exact ⟨inr (inl a), rfl⟩
    exact i.lastCases ⟨inl a, rfl⟩ fun i => ⟨inr (inr (i, a)), rfl⟩
  rintro (a | a | ⟨i, a⟩) <;> simp [reindex_sigma_of_admissible]

end AlgebraicCoordinates.P
