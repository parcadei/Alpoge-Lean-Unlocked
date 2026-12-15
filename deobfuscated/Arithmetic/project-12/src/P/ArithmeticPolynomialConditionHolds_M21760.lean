module
public import P.LocalUnitCoordinateEstimate_M03396

@[expose] public section

noncomputable section
namespace w_arith.V.AffineRatioCover
open AbcStatement_1 NumberField MvPolynomial w_arith.V.AffineRatioCover.MultiplicativeMajorantFamily

theorem arithmetic_polynomial_condition_holds_1 : projective_image_arithmetic_polynomial_condition := by
  classical
  intro P m k N f hf C
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hf (funext h)
  obtain ⟨j₀, degree_budget⟩ := P.proper
  obtain ⟨Lr, hLr⟩ := exists_uniform_infinite_place_bound C.r
  obtain ⟨CompatibleTorsionAction, hLc⟩ := exists_uniform_infinite_place_bound fun q : Fin C.compact_product_measure_estimate × Fin N × Fin C.valuation_monomial_lt_comparison => C.c q.1 q.2.1 q.2.2
  let e := (Fintype.equivFin
    {q : Fin C.compact_product_measure_estimate × Fin C.valuation_monomial_lt_comparison × Fin m // P.der_117 (C.u q.1 q.2.1 q.2.2) ≠ 0}).symm
  let gen : (Fin (P.M + 1) ⊕ Fin (P.M + 1)) ⊕ (Fin N ⊕ Bool) ⊕
      ((Fin C.compact_product_measure_estimate × Fin C.valuation_monomial_lt_comparison × Fin m) ⊕ (Fin C.compact_product_measure_estimate × Fin C.valuation_monomial_lt_comparison × Fin m)) ⊕
      ((Fin C.compact_product_measure_estimate × Fin C.valuation_monomial_lt_comparison × Fin m × Fin P.n) ⊕ (Fin C.compact_product_measure_estimate × Fin C.valuation_monomial_lt_comparison × Fin m × Fin P.n)) → P.K :=
    Sum.elim (Sum.elim P.x fun b => (P.x b)⁻¹) <|
      Sum.elim (Sum.elim f fun c => bif c then (f i₀)⁻¹ else (aeval P.x (P.g j₀))⁻¹) <|
        Sum.elim
          (Sum.elim (fun q => P.der_117 (C.u q.1 q.2.1 q.2.2))
            fun q => (P.der_117 (C.u q.1 q.2.1 q.2.2))⁻¹)
          (Sum.elim (fun q => C.u q.1 q.2.1 q.2.2.1 q.2.2.2) fun q => (C.u q.1 q.2.1 q.2.2.1 q.2.2.2)⁻¹)
  refine ⟨_, C.den * (C.compact_product_measure_estimate * C.valuation_monomial_lt_comparison * Lr * CompatibleTorsionAction + 1), fun a => C.u (e a).1.1 (e a).1.2.1 (e a).1.2.2,
    Finset.univ.image gen, Nat.mul_pos C.den_pos (Nat.succ_pos _), fun a i => (C.unit _ _ _ i).1,
    fun a => (e a).2, ?_⟩
  intro F _ _ z hG
  have mem : ∀ q, gen q ∈ z.A := fun q => hG _ (Finset.mem_image_of_mem gen (Finset.mem_univ q))
  have hx : ∀ b, P.x b ∈ z.A := fun b => mem (.inl (.inl b))
  have hxi : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => mem (.inl (.inr b))
  have hf : ∀ i, f i ∈ z.A := fun i => mem (.inr (.inl (.inl i)))
  have hfi : (f i₀)⁻¹ ∈ z.A := mem (.inr (.inl (.inr true)))
  have hgi : (aeval P.x (P.g j₀))⁻¹ ∈ z.A := mem (.inr (.inl (.inr false)))
  have blo_104 : ∀ t a l, P.der_117 (C.u t a l) ∈ z.A := fun t a l => mem (.inr (.inr (.inl (.inl (t, a, l)))))
  have hJi : ∀ t a l, (P.der_117 (C.u t a l))⁻¹ ∈ z.A :=
    fun t a l => mem (.inr (.inr (.inl (.inr (t, a, l)))))
  have hu : ∀ t a l i, C.u t a l i ∈ z.A := fun t a l i => mem (.inr (.inr (.inr (.inl (t, a, l, i)))))
  have hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A := fun t a l i => mem (.inr (.inr (.inr (.inr (t, a, l, i)))))
  have hy : z.val (f i₀) ≠ 0 := (map_inv_of_mem z (hf i₀) hfi hi₀).2
  choose transform_complex_function estimate_of_bounded_index constantH_1 hbF huF using fun w : FinitePlace F =>
    local_unit_coordinate_estimate P C z hx hxi hf blo_104 hu hui hy (R := C.den * (C.compact_product_measure_estimate * C.valuation_monomial_lt_comparison * Lr * CompatibleTorsionAction + 1))
      (Dvd.intro _ rfl) w
  choose combined_coordinate_index aI h_loc_6318 h_loc_14671 using fun w : InfinitePlace F =>
    infinite_place_coordinate_bound P C z hx hxi hf blo_104 hy (R := C.den * (C.compact_product_measure_estimate * C.valuation_monomial_lt_comparison * Lr * CompatibleTorsionAction + 1)) w
      (fun t ξ hξ => hLr t F w ξ hξ) (fun t i a ξ hξ => hLc (t, i, a) F w ξ hξ)
      (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ C.den_pos))
  refine ⟨fun h => hy (congrFun h i₀), fun a => (map_inv_of_mem z (blo_104 _ _ _) (hJi _ _ _) (e a).2).2,
    fun a i => (map_inv_of_mem z (hu _ _ _ _) (hui _ _ _ _) (C.unit _ _ _ i).1).2, ⟨j₀, ?_⟩,
    fun l w => e.symm ⟨(combined_coordinate_index w, aI w, l), h_loc_6318 w l⟩, fun l w => e.symm ⟨(transform_complex_function w, estimate_of_bounded_index w, l), constantH_1 w l⟩, ?_, ?_, ?_⟩
  · rw [← (place_aeval z P.x hx (P.g j₀)).2]
    exact (map_inv_of_mem z (place_aeval z P.x hx (P.g j₀)).1 hgi degree_budget).2
  · intro w i
    simpa only [Equiv.apply_symm_apply] using h_loc_14671 w i
  · intro w i
    simpa only [Equiv.apply_symm_apply] using hbF w i
  · intro w hR hM l i
    simpa only [Equiv.apply_symm_apply] using huF w hR hM l i

end w_arith.V.AffineRatioCover
