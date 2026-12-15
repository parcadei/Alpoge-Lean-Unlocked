import P.NumberFieldExtensionCondition_M17326

set_option autoImplicit false

noncomputable section
namespace AlgebraicCoordinates_1
open IntermediateField Filter ValuedFieldExtensions_6 E291425 ENNReal

def SublatticeShiftAndTailConditions (σ : RationalUltrascale) (K : σ.I → translated_modular_norm) : Prop := ∀ C : ℕ, σ.uniform_bound_of_projective_generators (fun i =>
  C * (Module.finrank ℚ (K i).F : ℝ) ^ (C + 1) * (1 + Real.log |(NumberField.discr (K i).F : ℝ)|)) = 0

theorem arithmetic_valuation_hypothesis_3.dual_coordinate_evaluation {Ω B : Type} [Field Ω] [Algebra base_field Ω] [Fintype B] {n : ℕ} (hV : number_field_extension_condition_16)
    (D : Fin n → Derivation base_field Ω Ω) (y : Fin n → Ω) (hy : ∀ a b, D a (y b) = if a = b then 1 else 0)
    (u : B → Fin n → Ω) (hu : ∀ β, eval_coordinate_pair D (u β) ≠ 0) (alg : ∀ β i, IsAlgebraic (adjoin base_field (Set.range y)) (u β i))
    (ε : ℝ) (hε : 0 < ε) : ∃ G : Finset Ω, (∀ g ∈ G, g ∈ Subfield.closure (Set.range (augmented_coordinates_3 y u))) ∧
      ∀ (σ : RationalUltrascale) (z : w_arith.V.FieldValuedPoint Ω σ.Q) (K : σ.I → translated_modular_norm), SublatticeShiftAndTailConditions σ K → (∀ g ∈ G, g ∈ z.A) →
        (∀ᶠ i in σ.U, ∀ g ∈ G, σ.rep (z.val g) i ∈ (K i).F) →
        σ.valuation_family_bound (fun β => z.val (eval_coordinate_pair D (u β))) (fun β i => z.val (u β i))
          (ENNReal.ofReal ε * σ.recursive_weight_bound fun o => z.val (augmented_coordinates_3 y u o)) := by
  classical
  obtain ⟨hj, G, hG, C, hC⟩ := hV Ω B n D y u hy hu alg ε hε
  let x : _ ⊕ B → Ω := Sum.elim (augmented_coordinates_3 y u) fun β => eval_coordinate_pair D (u β)
  have x0 : ∀ o, x o ≠ 0 := Sum.rec (augmented_coordinates_ne_zero hy hu) hu
  have summand_witt_lift : ∀ o, x o ∈ Subfield.closure (Set.range (augmented_coordinates_3 y u)) := Sum.rec (fun o => Subfield.subset_closure ⟨o, rfl⟩) hj
  obtain ⟨G', h1, h2, h3⟩ : ∃ G' : Finset Ω, (∀ g ∈ G', g ∈ Subfield.closure (Set.range (augmented_coordinates_3 y u))) ∧ G ⊆ G' ∧
      ∀ o, x o ∈ G' ∧ (x o)⁻¹ ∈ G' := by
    refine ⟨G ∪ (Finset.univ.image x ∪ Finset.univ.image fun o => (x o)⁻¹), fun g hg => ?_, Finset.subset_union_left,
      fun o => ?_⟩
    · simp only [Finset.mem_union, Finset.mem_image] at hg
      obtain hg | ⟨o, -, rfl⟩ | ⟨o, -, rfl⟩ := hg
      exacts [hG g hg, summand_witt_lift o, inv_mem (summand_witt_lift o)]
    · simp only [Finset.mem_union, Finset.mem_image]
      exact ⟨.inr (.inl ⟨o, Finset.mem_univ _, rfl⟩), .inr (.inr ⟨o, Finset.mem_univ _, rfl⟩)⟩
  refine ⟨G', h1, fun σ z K hT hz hK => ?_⟩
  refine ⟨fun i => ε * affineHeight_1 (fun o => σ.rep (z.val (augmented_coordinates_3 y u o)) i) + C * (Module.finrank ℚ (K i).F : ℝ) ^ (C + 1) *
    (1 + Real.log |(NumberField.discr (K i).F : ℝ)|), ?_, (σ.projective_bound_add_le _ _).trans ?_⟩
  · obtain ⟨K', shifted_commutator_sandwich_eq_zero, mul_106⟩ : ∃ K' : σ.I → translated_modular_norm, (∀ i, ∀ g ∈ G', σ.rep (z.val g) i ∈ (K' i).F) ∧ ∀ᶠ i in σ.U, K i = K' i := by
      refine ⟨fun i => if ∀ g ∈ G', σ.rep (z.val g) i ∈ (K i).F then K i else translated_modular_norm.gen fun g : G' => σ.rep (z.val g) i,
        fun i g hg => ?_, hK.mono fun i h => (if_pos h).symm⟩
      beta_reduce
      split_ifs with h
      exacts [h g hg, translated_modular_norm.coordinate_mem_generated_field (fun g : G' => σ.rep (z.val g) i) ⟨g, hg⟩]
    filter_upwards [mul_106, σ.eventually_exists_rational_point_extension z G' hz K' shifted_commutator_sandwich_eq_zero] with i e ⟨z', _, definable_formula_exists_arrays⟩
    rw [e]
    generalize K' i = K at z' definable_formula_exists_arrays ⊢
    have nz : ∀ o, z'.val (x o) ≠ 0 := fun o => by
      rw [w_arith.V.FieldValuedPoint.val, dif_pos (definable_formula_exists_arrays _ (h3 o).1).1]
      refine left_ne_zero_of_mul_eq_one (b := z'.φ ⟨_, (definable_formula_exists_arrays _ (h3 o).2).1⟩) ?_
      rw [← map_mul, ← map_one z'.φ]
      exact congrArg _ (Subtype.ext (mul_inv_cancel₀ (x0 o)))
    refine ⟨K, fun β => z'.val (eval_coordinate_pair D (u β)), fun β k => z'.val (u β k), fun β => (definable_formula_exists_arrays _ (h3 (.inr β)).1).2.symm,
      fun β k => (definable_formula_exists_arrays _ (h3 (.inl (some (.inr (β, k))))).1).2.symm, fun β => ⟨nz (.inr β),
        fun k => nz (.inl (some (.inr (β, k))))⟩, fun a b => (hC K.F z' (fun g hg => (definable_formula_exists_arrays g (h2 hg)).1) a b).trans ?_⟩
    have d1 : (1 : ℝ) ≤ Module.finrank ℚ K.F := by exact_mod_cast Module.finrank_pos
    have h_loc_19327 : 0 ≤ Real.log |(NumberField.discr K.F : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
    rw [show (fun o => σ.rep (z.val (augmented_coordinates_3 y u o)) i) = fun o => (z'.val (augmented_coordinates_3 y u o) : base_field) from
      funext fun o => (definable_formula_exists_arrays _ (h3 (.inl o)).1).2.symm, affine_height_embedding_1, add_mul, mul_assoc ε, div_mul_cancel₀ _ (by linarith)]
    exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) d1)
  · have a1 := σ.filter_weight_le_of_eventually_le (C := 0) (g := fun i => affineHeight_1 fun o => σ.rep (z.val (augmented_coordinates_3 y u o)) i) zero_le_one hε.le
      (.of_forall fun i => ((one_mul _).trans (add_zero _).symm).le)
    rw [hT C, add_zero]
    rwa [ENNReal.ofReal_one, one_mul] at a1

end AlgebraicCoordinates_1
