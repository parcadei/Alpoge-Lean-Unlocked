import P.ExistsPolynomialRelationOfFinrankLt_M38577

namespace w_arith.UniformTestBounds
namespace IntegralValuedExtensions
open has_bounded_polynomial_representation.V IsLocalRing
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {U : ValuationSubring L} {f x y : L}

theorem mem_of_mem_generated_subring {φ : L} (h : φ ∈ ({f, f⁻¹} : Set L)) (hU : φ ∈ U) : gen W.toSubring {φ} ≤ exists_column_choice_for_det_product W f U := fun x hx =>
  Subring.subset_closure ⟨φ, h, hU, 1, one_mem _, map_one _, by
    rw [one_mul]; exact isIntegral_algebraMap (x := (⟨x, hx⟩ : gen W.toSubring {φ}))⟩

theorem mem_residue_set_of_plane_le (h : f ∈ U) : f ∈ exists_column_choice_for_det_product W f U := mem_of_mem_generated_subring (.inl rfl) h (coordinate_mem_generated_field rfl)

theorem inverse_mem_enlargement (h : f⁻¹ ∈ U) : f⁻¹ ∈ exists_column_choice_for_det_product W f U := mem_of_mem_generated_subring (.inr rfl) h (coordinate_mem_generated_field rfl)

theorem algebra_map_mem_of_abs_le_one (a : W) : algebraMap K L a ∈ exists_column_choice_for_det_product W f U := (U.mem_or_inv_mem f).elim
  (fun h => mem_of_mem_generated_subring (.inl rfl) h (algebra_map_mem_gen_1 a.2)) fun h => mem_of_mem_generated_subring (.inr rfl) h (algebra_map_mem_gen_1 a.2)

theorem pole_set_sub_constant (a : W) : exists_bounded_irreducible_cover W (x - algebraMap K L a) = exists_bounded_irreducible_cover W x := by
  ext V
  have m := (V.above a).2 a.2
  refine ⟨fun h => ⟨by simpa using add_mem h.1 m, fun b => ?_⟩, fun h => ⟨sub_mem h.1 m, fun b => ?_⟩⟩
  · simpa using h.2 (b - a)
  · simpa [sub_sub] using h.2 (a + b)

theorem valuation_inv_lt_one_iff : U.valuation x⁻¹ < 1 ↔ x = 0 ∨ x ∉ U := by
  rcases eq_or_ne x 0 with rfl | x0
  · simp
  · rw [← U.valuation_le_one_iff, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 (by simpa using x0))]
    simp only [x0, false_or, not_le]

variable [IsAlgClosed K] [CharZero K] [Mie_100 K L] (h : PolynomialEncodingHypotheses) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem bounded_multiplier_of_cell_bounds (hf : Transcendental K f) (hU : UniformSectionFrameBounds W U) (hx : ∀ U', UniformSectionFrameBounds W U' → exists_column_choice_for_det_product W f U = exists_column_choice_for_det_product W f U' → x ∈ U') :
    x ∈ exists_column_choice_for_det_product W f U := by
  obtain ⟨_, _, -, hb, hQ⟩ := h.basic K L W hW
  by_cases m : TranslatedFrame K U f
  · rw [(h.integral_valuation_test K L W hW f hf U hU).2.2.2.2.2.1 m]
    exact hx U hU rfl
  exact h.locality K L W hW f hf U hU m x (fun b _ e => (((hb b).2 x).2.1.1 (hx _ (hb b).1 e.symm)).1)
    fun Q e => (((hQ Q).2 x).2.1.1 (hx _ (hQ Q).1 e.symm)).1

theorem shift (hf : Transcendental K f) (hU : UniformSectionFrameBounds W U) (a : W) (hx : x ∈ exists_column_choice_for_det_product W f U ∨ x⁻¹ ∈ exists_column_choice_for_det_product W f U) :
    x + algebraMap K L a ∈ exists_column_choice_for_det_product W f U ∨ (x + algebraMap K L a)⁻¹ ∈ exists_column_choice_for_det_product W f U := by
  obtain ⟨-, -, le, inv, -⟩ := h.integral_valuation_test K L W hW f hf U hU
  by_cases m : x ∈ exists_column_choice_for_det_product W f U
  · exact .inl (add_mem m (algebra_map_mem_of_abs_le_one a))
  have m' := hx.resolve_left m
  have x0 : x ≠ 0 := fun e => m (e ▸ zero_mem _)
  have l : U.valuation x⁻¹ < 1 := ((U.valuation_le_one_iff _).2 (le m')).lt_of_ne fun e => m (inv_inv x ▸ inv _ m' e)
  have := inv _ (add_mem (one_mem _) (mul_mem m' (algebra_map_mem_of_abs_le_one a))) (U.valuation.map_one_add_of_lt (by
    rw [map_mul]; exact mul_lt_one_of_lt_of_le l ((U.valuation_le_one_iff _).2 ((hU _).2 a.2))))
  refine .inr ?_
  convert mul_mem m' this using 1
  rw [← mul_inv, mul_add, mul_one, mul_inv_cancel_left₀ x0]

theorem bounded_cover_add (a : ∀ U, UniformSectionFrameBounds W U → x ∈ U ∨ y ∈ U) : exists_bounded_irreducible_cover W x ⊆ exists_bounded_irreducible_cover W (x + y) := fun V m => by
  obtain ⟨_, _, hV, hb, -⟩ := h.basic K L W hW
  obtain ⟨_, -, mv, -⟩ := hV V
  have t := (mv x).1 m
  obtain ⟨P, hP⟩ := specialization_comparison (t := (V.dist_le_of_rare_residue_error x)⁻¹) (fun e => t (IsAlgebraic.inv_iff.1 e)) 0
  have x0 : V.dist_le_of_rare_residue_error x ≠ 0 := fun e => t (e ▸ isAlgebraic_zero)
  rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 (by simpa using x0))] at hP
  obtain ⟨hy, le⟩ := ((hb ⟨V, P⟩).2 y).2.1.1 ((a _ (hb ⟨V, P⟩).1).resolve_left fun e =>
    hP.not_ge (((hb ⟨V, P⟩).2 x).2.1.1 e).2)
  have e : P.1 (V.dist_le_of_rare_residue_error x + V.dist_le_of_rare_residue_error y) = P.1 (V.dist_le_of_rare_residue_error x) := P.1.map_add_eq_of_lt_left (le.trans_lt hP)
  refine (mv _).2 ?_
  rw [V.residue_reduction_add m.1 hy]
  exact transcendental_of_valuation_ne_one P (fun z => by rw [← e, z, map_zero] at hP; exact not_lt_zero hP) (e ▸ hP.ne')

theorem pole_set_add_eq_union (a : ∀ U, UniformSectionFrameBounds W U → x ∈ U ∨ y ∈ U) : exists_bounded_irreducible_cover W (x + y) = exists_bounded_irreducible_cover W x ∪ exists_bounded_irreducible_cover W y := by
  refine Set.Subset.antisymm (fun V m => ?_) (Set.union_subset (bounded_cover_add h hW a)
    (add_comm x y ▸ bounded_cover_add h hW fun U hU => (a U hU).symm))
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨_, -, mv, -⟩ := hV V
  have : x ∈ V.V ∧ y ∈ V.V := (a _ V.above).elim (fun e => ⟨e, by simpa using sub_mem m.1 e⟩)
    fun e => ⟨by simpa using sub_mem m.1 e, e⟩
  have t := (mv _).1 m
  rw [V.residue_reduction_add this.1 this.2] at t
  by_contra n
  exact t ((not_not.1 fun e => n (.inl ((mv _).2 e))).add (not_not.1 fun e => n (.inr ((mv _).2 e))))

theorem nonproportional_of_distinct_unit_residues (hf : Transcendental K f) (e : x + y = f) (a : ∀ U, UniformSectionFrameBounds W U → x ∈ U ∨ y ∈ U) (hU : UniformSectionFrameBounds W U)
    (hx : x ∈ U) (hy : y ∉ U) {U' : ValuationSubring L} (hU' : UniformSectionFrameBounds W U') (c : exists_column_choice_for_det_product W f U = exists_column_choice_for_det_product W f U') : y ∉ U' := by
  have pair_eq_code_of_equality : f ≠ 0 := fun z => hf (z ▸ isAlgebraic_zero)
  have exists_extension_matrix_data : f ∉ U := fun m => hy (by simpa [← e] using sub_mem m hx)
  have i : f⁻¹ ∈ exists_column_choice_for_det_product W f U := inverse_mem_enlargement ((U.mem_or_inv_mem f).resolve_left exists_extension_matrix_data)
  have dom := (h.integral_valuation_test K L W hW f hf U hU).2.2.2.2.2.2.2.1
  have l : U.valuation f⁻¹ < 1 := valuation_inv_lt_one_iff.2 (.inr exists_extension_matrix_data)
  have q : x * f⁻¹ = 1 - y * f⁻¹ := by rw [eq_sub_iff_add_eq, ← add_mul, e, mul_inv_cancel₀ pair_eq_code_of_equality]
  have m : x * f⁻¹ ∈ exists_column_choice_for_det_product W f U := bounded_multiplier_of_cell_bounds h hW hf hU fun U' hU' c => by
    have := ((dom U' hU').1 c _ i).1
    exact (a U' hU').elim (mul_mem · this) fun m => q ▸ sub_mem (one_mem _) (mul_mem m this)
  have l' := ((dom U' hU').1 c _ m).2 (by
    rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le l ((U.valuation_le_one_iff _).2 hx))
  intro m'
  rw [q, U'.valuation.map_one_sub_of_lt (by
    rw [map_mul, mul_comm]
    exact mul_lt_one_of_lt_of_le (((dom U' hU').1 c _ i).2 l) ((U'.valuation_le_one_iff _).2 m'))] at l'
  exact l'.false

theorem convergent_power_series_add (hf : Transcendental K f) (e : x + y = f) (a : ∀ U, UniformSectionFrameBounds W U → x ∈ U ∨ y ∈ U) (hU : UniformSectionFrameBounds W U) :
    x ∈ exists_column_choice_for_det_product W f U ∨ x⁻¹ ∈ exists_column_choice_for_det_product W f U := by
  by_cases hx : x ∈ U
  · refine .inl (bounded_multiplier_of_cell_bounds h hW hf hU fun U' hU' c => ?_)
    by_cases hy : y ∈ U
    · have : f ∈ U' := (h.integral_valuation_test K L W hW f hf U' hU').2.2.1 (c ▸ mem_residue_set_of_plane_le (e ▸ add_mem hx hy))
      exact (a U' hU').elim id fun m => by simpa [← e] using sub_mem this m
    · exact (a U' hU').resolve_right (nonproportional_of_distinct_unit_residues h hW hf e a hU hx hy hU' c)
  · exact .inr (bounded_multiplier_of_cell_bounds h hW hf hU fun U' hU' c => (U'.mem_or_inv_mem x).resolve_left (nonproportional_of_distinct_unit_residues h hW hf
      ((add_comm _ _).trans e) (fun U hU => (a U hU).symm) hU ((a U hU).resolve_left hx) hx hU' c))

theorem exists_rescaled_parameter_bounds (hx : Transcendental K x) (hy : Transcendental K y) : ∃ f, Transcendental K f ∧
    exists_bounded_irreducible_cover W f = exists_bounded_irreducible_cover W x ∪ exists_bounded_irreducible_cover W y ∧ ∀ U, UniformSectionFrameBounds W U → (x ∈ exists_column_choice_for_det_product W f U ∨ x⁻¹ ∈ exists_column_choice_for_det_product W f U) ∧
      (y ∈ exists_column_choice_for_det_product W f U ∨ y⁻¹ ∈ exists_column_choice_for_det_product W f U) := by
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨c, hc⟩ := projection_of_general_position (W := W) (σ := Fin 2) (exists_polynomial_relation_of_finrank_lt (K := K) x y)
  have a : ∀ U, UniformSectionFrameBounds W U → (x - algebraMap K L (c 0))⁻¹ ∈ U ∨ (y - algebraMap K L (c 1))⁻¹ ∈ U := fun U hU => by
    have := hc U hU
    rw [Fin.exists_fin_two] at this
    refine this.imp ?_ ?_ <;>
      exact fun l => (U.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ l)
  have s : ∀ z, Transcendental K z → ∀ b : W, exists_bounded_irreducible_cover W (z - algebraMap K L b)⁻¹ = exists_bounded_irreducible_cover W z := fun z hz b =>
    (h.closure K L W hW _ fun e => hz (by simpa using e.add (isAlgebraic_algebraMap (b : K)))).2.2.1.trans
      (pole_set_sub_constant b)
  have e := pole_set_add_eq_union h hW a
  rw [s x hx, s y hy] at e
  obtain ⟨V, m⟩ := (h.closure K L W hW x hx).2.1
  have t := ((hV V).2.2.2 _ (e.ge (.inl m))).1
  refine ⟨_, t, e, fun U hU => ⟨?_, ?_⟩⟩
  · simpa using shift h hW t hU (c 0) (x := x - algebraMap K L (c 0))
      (by simpa using (convergent_power_series_add h hW t rfl a hU).symm)
  · simpa using shift h hW t hU (c 1) (x := y - algebraMap K L (c 1))
      (by simpa using (convergent_power_series_add h hW t (add_comm _ _) (fun U hU => (a U hU).symm) hU).symm)

end IntegralValuedExtensions
open IntegralValuedExtensions

theorem projection_family_of_valuation_transfer (h : PolynomialEncodingHypotheses) : siegel_family_valued_extension_condition := by
  intro K L _ _ _ _ _ _ W hW s ne
  induction ne using Finset.Nonempty.cons_induction with
  | singleton x =>
    refine fun t => ⟨x, t x (by simp), by simp, fun U hU y hy => ?_⟩
    rw [Finset.mem_singleton.1 hy]
    exact (U.mem_or_inv_mem x).imp mem_residue_set_of_plane_le inverse_mem_enlargement
  | cons x s n ne ih =>
    intro t
    obtain ⟨y, hy, e, m⟩ := ih fun z hz => t z (Finset.mem_cons_of_mem hz)
    obtain ⟨f, hf, e', m'⟩ := exists_rescaled_parameter_bounds h hW (t x (Finset.mem_cons_self _ _)) hy
    refine ⟨f, hf, by rw [e', e]; simp [Set.iUnion_or, Set.iUnion_union_distrib], fun U hU z hz => ?_⟩
    rcases Finset.mem_cons.1 hz with rfl | hz
    · exact (m' U hU).1
    · have := ((h.integral_valuation_test K L W hW f hf U hU).2.2.2.2.2.2.2.2 y hy (m' U hU).2).1
      exact (m U hU z hz).imp (this ·) (this ·)

end w_arith.UniformTestBounds
