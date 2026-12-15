import P.SharpConductorHypotheses_M17918
import P.FgAdjoinAndIsTranscendenceBasis_M56856
import P.ExistsIntermediateFieldWithIndepGenera_M16555
set_option autoImplicit false

namespace ProjectiveVarieties_1.C
open MvPolynomial Set IntermediateField ProjectiveVarieties_1.B

theorem binary_polynomial_absolute_value_condition.prime_specialization_of_uniformizer (o : SharpConductorHypotheses) {N n d : ℕ} {K Ω R : Type} [Field K] [NumberField K] [Field Ω] [IsAlgClosed Ω] [Field R] [Algebra K Ω]
    [Algebra Ω R] {S} {I : Ideal (is_polynomial_map N K)} {x : Fin N → R} (g : BirationalCase_1.PointTransferHypotheses n d S I)
    (f : BirationalCase_1.IsFunctionField_1 (I.map (map (algebraMap K Ω))) x) : GT.GeneralType_1 Ω R ∧ ∃ (T : Set (is_polynomial_map N Ω)) (ξ : Fin N → R),
      (∀ A ∈ T, A.totalDegree ≤ d + 1) ∧ (∀ P, aeval ξ P = 0 ↔ ∀ z : Fin N → Ω, (∀ A ∈ T, eval z A = 0) → eval z P = 0) ∧
        adjoin Ω (range ξ) = ⊤ := by
  obtain ⟨cont_diff_at_smul_fderiv_apply, cut, gt, -⟩ := g
  obtain ⟨l⟩ : Nonempty (Fin N) := ⟨⟨0, n.succ_pos.trans_le (((o.exists_bihomogeneous_coordinates N n K I).2 cont_diff_at_smul_fderiv_apply).2.2 inferInstance)⟩⟩
  have n0 : x l ≠ 0 := fun z => by
    obtain ⟨P, -, a, b⟩ := cont_diff_at_smul_fderiv_apply.integral Ω (algebraMap K Ω)
    exact X_ne_zero l (b _ ((a _).2 fun _ => ⟨0, Ideal.mul_mem_left _ _ ((f.1 _ 1 (isHomogeneous_X Ω l)).2 ((aeval_X x l).trans z))⟩)
      (isHomogeneous_X Ω l))
  have top := polynomial_map_differential_condition.exists_intermediate_field_with_indep_generators n0 f.2
  have one : ((x l)⁻¹ • x) l = 1 := inv_mul_cancel₀ n0
  have e : ∀ (P : is_polynomial_map N Ω) m, P.IsHomogeneous m → (P ∈ I.map (map (algebraMap K Ω)) ↔ aeval ((x l)⁻¹ • x) P = 0) := fun P m h => by
    rw [f.1 P m h, polynomial_map_differential_condition.scalar_of_preserves_annihilator h, mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero n0))]
  generalize (x l)⁻¹ • x = ξ at top one e
  refine ⟨?_, insert (X l - 1) (map (algebraMap K Ω) '' {g | g ∈ I ∧ g.IsHomogeneous d}), ξ, ?_, fun P => ⟨fun z w h => ?_, binary_polynomial_absolute_value_condition.aeval_eq_zero_of_vanishing ?_⟩, top⟩
  · let _ := ((algebraMap Ω R).comp (algebraMap K Ω)).toAlgebra
    have : IsScalarTower K Ω R := .of_algebraMap_eq fun _ => rfl
    obtain ⟨R₀, _, _, j, x₀, a, b, c⟩ := binary_polynomial_absolute_value_condition.fg_adjoin_and_is_transcendence_basis (K := K) one
    refine o.sub K Ω R R₀ j (gt R₀ x₀ ⟨fun P m h => ?_, c⟩) ((congrArg IntermediateField.FG top).mp (fg_adjoin_of_finite (finite_range ξ)))
      ⟨fun z => isAlgebraic_algebraMap (⟨z, adjoin.mono _ _ _ a (top.ge mem_top)⟩ : adjoin Ω (range j))⟩
    rw [← b, ← aeval_map_algebraMap Ω, ← e _ m (h.map _)]
    exact (SetLike.ext_iff.1 (o.field N K Ω I).1 P).symm
  · rintro _ (rfl | ⟨A, h, rfl⟩)
    · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_X l).trans_le (Nat.le_add_left 1 d)) (totalDegree_one.trans_le (Nat.zero_le _)))
    · exact (h.2.map _).totalDegree_le.trans d.le_succ
  · refine polynomial_map_differential_condition.vanishing_of_homogeneous_saturation (G := fun A : {g : is_polynomial_map N K | g ∈ I ∧ g.IsHomogeneous d} => map (algebraMap K Ω) A.1) (c := 1) (w := w) one
      (fun Q m a b => ?_) (fun A => h _ (.inr ⟨A, A.2, rfl⟩)) (sub_eq_zero.1 (by simpa using h _ (.inl rfl))) P z
    rw [one_smul] at b
    have := ((Ideal.map_mono (show I ≤ exists_nsmul_mem_lattice_span _ from fun A u => (cut A).1 u)).trans
      ((o.sat N K (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d})).2.2.2.2.2.2 Ω (algebraMap K Ω)).1) ((e Q m a).2 b) l
    rwa [Ideal.map_span, image_eq_range] at this
  · rintro _ (rfl | ⟨A, h, rfl⟩)
    · rw [map_sub, aeval_X, map_one, one, sub_self]
    · exact (e _ d (h.2.map _)).1 (Ideal.mem_map_of_mem _ h.1)

theorem ideal_bound_of_sharp_conductor : SharpConductorHypotheses → function_field_aut_card_bound := by
  intro o
  obtain ⟨G, coordinate_field_condition_reindex, h⟩ := o.maps
  refine ⟨fun σ => G (σ + 1), coordinate_field_condition_reindex.comp Computable.succ, ?_⟩
  intro σ N n d K _ _ S hσ I R _ _ x g f
  obtain ⟨gt, T, ξ, a, b, c⟩ := binary_polynomial_absolute_value_condition.prime_specialization_of_uniformizer o g f
  exact binary_polynomial_absolute_value_condition.scalar_tower_polynomial_comparison.trans (h _ R (σ + 1) N _ ξ (by omega) ⟨T, fun A u => (a A u).trans (by omega), rfl⟩ b c R gt)

end ProjectiveVarieties_1.C
