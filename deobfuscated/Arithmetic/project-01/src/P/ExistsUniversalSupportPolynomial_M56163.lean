import P.RadicalModuleHypotheses_M20782
import P.ExistsPolynomialRelationsOfIntegral_M01228

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1
open MvPolynomial NumberField Module
open SmoothHypersurfaces_1 (Pol_100)

namespace FieldGenerators

theorem polynomial_size_bounds_mono_2 {L : Type} [Field L] {H H' : ℝ} {x : L} (h : Pol_100 H x) (l : H ≤ H') : Pol_100 H' x :=
  ⟨h.1.imp fun _ a => ⟨a.1, a.2.1.trans l, a.2.2⟩, fun ι => (h.2 ι).trans l⟩

theorem bound (st : uniform_bound_of_local_polynomial_conditions) (sr : SmoothHypersurfaces_1.specialized_root_polynomial_size_bound) {ι κ ν : Type} [Fintype ι] [Fintype κ] (T : κ → MvPolynomial ι ℚ) (W : ν → MvPolynomial ι ℚ)
    (alg : ∀ (K : Type) [Field K] [CharZero K] (x : ι → K), (∃ l, aeval x (W l) ≠ 0) →
      ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun a => aeval x (T a))) (x i)) (r : ℕ) :
    ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (y : ι → L) (H : ℝ), finrank ℚ L ≤ r → 1 ≤ H → (∃ l, aeval y (W l) ≠ 0) →
      (∀ a, Pol_100 H (aeval y (T a))) → ∀ i, Pol_100 (c * H ^ c) (y i) := by
  refine st ι (fun c L _ _ y => ∀ H : ℝ, finrank ℚ L ≤ r → 1 ≤ H → (∃ l, aeval y (W l) ≠ 0) → (∀ a, Pol_100 H (aeval y (T a))) →
    ∀ i, Pol_100 (c * H ^ c) (y i)) (fun c c' l F _ _ y h H h1 h2 h3 h4 i => polynomial_size_bounds_mono_2 (h H h1 h2 h3 h4 i) (mono h2 l)) fun K _ _ x _ => ?_
  by_cases o : ∃ l, aeval x (W l) ≠ 0
  · have e : (Set.range fun a => aeval x (T ((Fintype.equivFin κ).symm a))) = Set.range fun a => aeval x (T a) :=
      (Fintype.equivFin κ).symm.surjective.range_comp fun a => aeval x (T a)
    obtain ⟨u, Q, u0, hQ⟩ := exists_polynomial_relations_of_integral (fun a => T ((Fintype.equivFin κ).symm a)) x (by rw [e]; exact alg K x o)
    choose c hc using fun i => sr _ r (Q i)
    exact ⟨u, ∑ i, c i, u0, fun F _ _ y hy hu H h1 h2 _ h4 i => polynomial_size_bounds_mono_2 (hc i F _ (y i) H h1 h2 (fun a => h4 _) (hQ F y hy hu i).1
      (hQ F y hy hu i).2) (mono h2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))⟩
  · exact ⟨1, 0, by simp, fun F _ _ y hy _ H _ _ h3 => h3.elim fun l n => absurd (hy _ (by_contra fun z => o ⟨l, z⟩)) n⟩

variable (combine_algebra_blocks : adjoint_quadratic_local_valuation_hypothesis) {s N d : ℕ} {K : Type} [Field K] [CharZero K]
include combine_algebra_blocks

theorem derivation_eq_on_transcendence_basis {F : matrix_coordinate_polynomial s N K} (h : matrix_polynomial_degree_bound d F) (D : Derivation ℚ K K) (z : ∀ α : relation_monomials s N d, D (F.coeff α.1) = 0) : derive_matrix_polynomial D F = 0 := by
  refine MvPolynomial.ext _ _ fun α => (((combine_algebra_blocks s N K F).2.2.2.2.2.2.2.2.2 ℚ D).1 α).trans ?_
  by_cases m : α ∈ relation_monomials s N d
  · exact z ⟨α, m⟩
  · rw [notMem_support_iff.1 fun a => m (h a), map_zero]
    rfl

theorem map_coefficients_of_algebra_compatibility {F : matrix_coordinate_polynomial s N K} (g : GL (Fin N) K) {I : Fin N × Fin N → RelationTerm s N →₀ ℕ} (t : (weighted_partial_coeff_matrix I F).det ≠ 0) (D : Derivation ℚ K K)
    (h1 : derive_matrix_polynomial D F = 0) (h2 : derive_matrix_polynomial D (matrix_action_on_polynomial g.val F) = 0) : g.val.map D = 0 := by
  have z : ∀ w : Matrix (Fin N) (Fin N) K, matrix_action_on_polynomial w (0 : matrix_coordinate_polynomial s N K) = 0 := fun w => map_zero _
  rw [((combine_algebra_blocks s N K F).2.2.2.2.2.2.2.2.2 ℚ D).2.2.2 g, h1, z, zero_add, (combine_algebra_blocks s N K F).2.2.2.2.2.2.2.1, ← Matrix.mul_assoc, Units.mul_inv,
    Matrix.one_mul] at h2
  have h3 := congrArg (matrix_action_on_polynomial (g⁻¹).val) h2
  rw [(combine_algebra_blocks s N K _).2.1, Units.mul_inv, (combine_algebra_blocks s N K _).1, z] at h3
  have h4 := Matrix.eq_zero_of_mulVec_eq_zero t (v := fun r => (g.val.map D * (g⁻¹).val) r.1 r.2) (funext fun q =>
    ((combine_algebra_blocks s N K F).2.2.2.2.2.2.1 _ I q).symm.trans (by rw [h3]; rfl))
  have h5 : g.val.map D * (g⁻¹).val = 0 := Matrix.ext fun i j => congrFun h4 (i, j)
  rw [← Matrix.mul_one (g.val.map D), ← g.inv_mul, ← Matrix.mul_assoc, h5, Matrix.zero_mul]

theorem exists_universal_support_polynomial (x : relation_monomials s N d ⊕ Fin N × Fin N → K) :
    (∀ α, aeval x ((matrix_action_on_polynomial (Matrix.of fun i j => X (.inr (i, j))) (sum_relation_monomials fun β : relation_monomials s N d => X (.inl β)) :
      matrix_coordinate_polynomial s N (MvPolynomial (relation_monomials s N d ⊕ Fin N × Fin N) ℚ)).coeff α) =
        (matrix_action_on_polynomial (Matrix.of fun i j => x (.inr (i, j))) (sum_relation_monomials fun β => x (.inl β))).coeff α) ∧
    ∀ I, aeval x ((Matrix.of fun i j => X (.inr (i, j))).det * (weighted_partial_coeff_matrix I (sum_relation_monomials fun β : relation_monomials s N d => X (.inl β))).det :
      MvPolynomial (relation_monomials s N d ⊕ Fin N × Fin N) ℚ) =
        (Matrix.of fun i j => x (.inr (i, j))).det * (weighted_partial_coeff_matrix I (sum_relation_monomials fun β => x (.inl β))).det := by
  obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (relation_monomials s N d ⊕ Fin N × Fin N) ℚ →+* K, ∀ P, aeval x P = f P :=
    ⟨(aeval x : MvPolynomial (relation_monomials s N d ⊕ Fin N × Fin N) ℚ →ₐ[ℚ] K).toRingHom, fun _ => rfl⟩
  have fx : ∀ i, f (X i) = x i := fun i => (hf _).symm.trans (aeval_X x i)
  have e1 : map f (sum_relation_monomials fun β : relation_monomials s N d => X (.inl β)) = sum_relation_monomials fun β => x (.inl β) := by
    simp only [sum_relation_monomials, map_sum, map_monomial, fx]
  have e2 : (Matrix.of fun i j : Fin N => X (.inr (i, j))).map f = Matrix.of fun i j => x (.inr (i, j)) := Matrix.ext fun i j => fx _
  refine ⟨fun α => ?_, fun I => ?_⟩
  · rw [hf, ← coeff_map, ((combine_algebra_blocks s N _ _).2.2.2.2.2.1 K f).1, e1, e2]
  · rw [hf, map_mul, f.map_det, f.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, e2, ← ((combine_algebra_blocks s N _ _).2.2.2.2.2.1 K f).2.2.1, e1]

end FieldGenerators

attribute [local irreducible] relation_monomials matrix_action_on_polynomial sum_relation_monomials weighted_partial_coeff_matrix
open FieldGenerators in
theorem field_condition_of_polynomial_and_subfield_bounds : adjoint_quadratic_local_valuation_hypothesis → SmoothHypersurfaces_1.valuation_comparison_condition_8 → SmoothHypersurfaces_1.specialized_root_polynomial_size_bound → uniform_bound_of_local_polynomial_conditions → matrix_entry_size_of_polynomial_action := by
  intro combine_algebra_blocks adjoin_bound_of_polynomial_relation sr st s N d r
  obtain ⟨T, W, hT⟩ : ∃ (T : relation_monomials s N d ⊕ relation_monomials s N d → MvPolynomial (relation_monomials s N d ⊕ Fin N × Fin N) ℚ)
      (W : (Fin N × Fin N → RelationTerm s N →₀ ℕ) → MvPolynomial (relation_monomials s N d ⊕ Fin N × Fin N) ℚ), ∀ (K : Type) [Field K] [CharZero K]
        (x : relation_monomials s N d ⊕ Fin N × Fin N → K) (F : matrix_coordinate_polynomial s N K) (g : Matrix (Fin N) (Fin N) K), (sum_relation_monomials fun β => x (.inl β)) = F →
        (Matrix.of fun i j => x (.inr (i, j))) = g → (∀ α, aeval x (T (.inl α)) = x (.inl α)) ∧
          (∀ α, aeval x (T (.inr α)) = (matrix_action_on_polynomial g F).coeff α.1) ∧ ∀ I, aeval x (W I) = g.det * (weighted_partial_coeff_matrix I F).det := by
    refine ⟨Sum.elim (fun α => X (.inl α)) fun α => (matrix_action_on_polynomial (Matrix.of fun i j => X (.inr (i, j)))
      (sum_relation_monomials fun β : relation_monomials s N d => X (.inl β)) : matrix_coordinate_polynomial s N (MvPolynomial (relation_monomials s N d ⊕ Fin N × Fin N) ℚ)).coeff α.1,
      fun I => (Matrix.of fun i j => X (.inr (i, j))).det * (weighted_partial_coeff_matrix I (sum_relation_monomials fun β : relation_monomials s N d => X (.inl β))).det, ?_⟩
    rintro K _ _ x _ _ rfl rfl
    simp only [Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun α => aeval_X _ _, fun α => (exists_universal_support_polynomial combine_algebra_blocks x).1 α.1, (exists_universal_support_polynomial combine_algebra_blocks x).2⟩
  obtain ⟨c, hc⟩ := bound st sr T W (by
    rintro K _ _ x ⟨I, o⟩ i
    rw [(hT K x _ _ rfl rfl).2.2] at o
    obtain ⟨g, hg⟩ := (Matrix.isUnit_iff_isUnit_det _).2 (left_ne_zero_of_mul o).isUnit
    obtain ⟨t1, t2, -⟩ := hT K x _ _ rfl hg.symm
    refine ((adjoin_bound_of_polynomial_relation ℚ K).1 _ _).2 fun D hD => ?_
    have d1 : ∀ α, D (x (.inl α)) = 0 := fun α => hD _ ⟨.inl α, t1 α⟩
    rcases i with α | ⟨i, j⟩
    · exact d1 α
    · obtain ⟨m1, dot_product_singleton_words⟩ := (combine_algebra_blocks s N K 0).2.2.2.2.1 d fun β => x (.inl β)
      have z := map_coefficients_of_algebra_compatibility combine_algebra_blocks g (right_ne_zero_of_mul o) D (derivation_eq_on_transcendence_basis combine_algebra_blocks m1 D fun α => by rw [dot_product_singleton_words, d1])
        (derivation_eq_on_transcendence_basis combine_algebra_blocks (((combine_algebra_blocks s N K _).2.2.2.1 d m1).1 _) D fun α => hD _ ⟨.inr α, t2 α⟩)
      rw [hg] at z
      exact congrFun (congrFun z i) j) r
  refine ⟨c, fun L _ _ F g H hr hH hF ⟨I, t⟩ hS i j => ?_⟩
  obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := hT L (Sum.elim (fun α : relation_monomials s N d => F.coeff α.1) fun p : Fin N × Fin N => g.val p.1 p.2) F g.val
    ((combine_algebra_blocks s N L F).2.2.2.1 d hF).2.2.2 rfl
  refine hc L (Sum.elim (fun α : relation_monomials s N d => F.coeff α.1) fun p : Fin N × Fin N => g.val p.1 p.2) H hr hH
    ⟨I, (triple_sub_one_mul_eq_zero I).trans_ne (mul_ne_zero g.det_ne_zero t)⟩ ?_ (.inr (i, j))
  rintro (α | α)
  · rw [u1]
    exact (hS α.1).1
  · rw [mem_subfield_of_algebraic_sequence]
    exact (hS α.1).2

end ProjectiveVarieties_1
