module
public import P.FrameIndexWeight_M53790

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 w_arith.number_field_valuation_condition_1 Fintype
open scoped Nat

variable {g M s : ℕ}

private theorem map_aeval_int {σ A B F : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] [FunLike F A B]
    [RingHomClass F A B]
    (e : F) (v : σ → A) (P : MvPolynomial σ ℤ) : e (aeval v P) = aeval (fun i => e (v i)) P := by
  rw [← RingHom.coe_coe e, map_aeval, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

private theorem bounded_rename_of_injective_1 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 b P) : Bounded_1 b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem period_fraction_of_relative_polynomial (o : Option (Der_100 g M ⊕ Frame g M ⊕ (Fin g → Der_100 g M))) :
    period_fraction_map g (relative_polynomial_of_index g M o) = period_generator_1 g M (.inl o) :=
  IsFractionRing.lift_algebraMap _ _

private theorem period_algebra_relative_polynomial {k : ℕ} {u : Matrix (Fin g) (Fin g) ℂ → ℂ} (h : matrix_function_level_condition s M k u)
    (f : Frame g M) {F : polynomial_index_space_1 g} (hF : ∀ x : complex_coordinate_domain g, F.1 x = x.1 none ^ k * u (matrix_of_coordinates x.1)) :
    Alg_102 s (fun i => period_fraction_map g (relative_polynomial_of_rank M (f i))) (period_algebra_map g F) := by
  obtain ⟨P, hP0, hPb, hP⟩ := h f
  refine ⟨P, hP0, hPb, ?_⟩
  have wed_100 : (fun o : Option (Option (upper_triangular_indices g)) =>
      o.elim (period_algebra_map g F) fun i => period_fraction_map g (relative_polynomial_of_rank M (f i))) =
      fun o => period_algebra_map g (o.elim F fun i => theta_constant M (f i)) := by
    funext o
    cases o with
    | none => rfl
    | some i => exact IsFractionRing.lift_algebraMap _ _
  rw [wed_100, ← map_aeval_int (period_algebra_map g)]
  convert map_zero (period_algebra_map g)
  refine Subtype.ext (funext fun x => ?_)
  change w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 x (aeval _ P) = 0
  rw [map_aeval_int]
  convert hP (x.1 none, matrix_of_coordinates x.1) x.2 using 2
  congr 1
  funext o
  cases o with
  | none => exact hF x
  | some i => exact theta_coordinate_apply M (f i) x

theorem period_generator_of_frame (hR : bombieri_lang_height_condition g M s) (f : Frame g M)
    (o : Der_100 g M ⊕ Frame g M ⊕ (Fin g → Der_100 g M)) :
    Alg_102 s (fun i => period_fraction_map g (relative_polynomial_of_rank M (f i))) (period_generator_1 g M (.inl (some o))) := by
  obtain ⟨h1, h2, h3, -⟩ := hR
  rcases o with a | f' | E
  · exact period_algebra_relative_polynomial (h1 a) f fun x => (theta_coordinate_apply M a x).trans (by rw [pow_one])
  · exact period_algebra_relative_polynomial (h2 f') f (frame_index_apply M f')
  · exact period_algebra_relative_polynomial (h3 E) f (theta_matrix_polynomial_eval M E)

private def shift_variable_index (g : ℕ) :
    Option (upper_triangular_indices g) ⊕ Fin (g + 2) → Option (Option (upper_triangular_indices g) ⊕ Fin (g + 1)) :=
  Sum.elim (fun i => some (.inl i)) (Fin.snoc (α := fun _ => Option (Option (upper_triangular_indices g) ⊕ Fin (g + 1)))
    (fun j => some (.inr j)) none)

private theorem coordinate_index_injective_1 : Function.Injective (shift_variable_index g) := by
  rintro (i | j) (i' | j') h
  · simpa [shift_variable_index] using h
  · induction j' using Fin.lastCases <;> simp [shift_variable_index] at h
  · induction j using Fin.lastCases <;> simp [shift_variable_index] at h
  · induction j using Fin.lastCases <;> induction j' using Fin.lastCases <;> simp_all [shift_variable_index]

theorem period_scalar_of_frame (hR : bombieri_lang_height_condition g M s) (f : Frame g M) (c : Fin (g + 1) → Der_100 g M)
    (a : Der_100 g M) :
    Alg_102 s (Sum.elim (fun i => period_fraction_map g (relative_polynomial_of_rank M (f i))) fun j => period_scalar_of_rank_data_1 M (c j))
      (period_scalar_of_rank_data_1 M a) := by
  set c' : Fin (g + 2) → Der_100 g M := Fin.snoc (α := fun _ => Der_100 g M) c a with hc'
  obtain ⟨P, hP0, hPb, hP⟩ := hR.2.2.2 f c'
  refine ⟨rename (shift_variable_index g) P, fun h => hP0 (rename_injective _ coordinate_index_injective_1 (by rw [h, map_zero])),
    bounded_rename_of_injective_1 coordinate_index_injective_1 hPb, ?_⟩
  let W : Option (upper_triangular_indices g) ⊕ Fin (g + 2) → matrix_index_family_3 g :=
    Sum.elim (fun i => polynomial_algebra_map g (theta_constant M (f i))) fun j => theta_period_value M (c' j)
  have wed_100 : (fun o : Option (Option (upper_triangular_indices g) ⊕ Fin (g + 1)) => o.elim (period_scalar_of_rank_data_1 M a)
      (Sum.elim (fun i => period_fraction_map g (relative_polynomial_of_rank M (f i))) fun j => period_scalar_of_rank_data_1 M (c j))) ∘
      shift_variable_index g = fun i => algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) (W i) := by
    funext i
    rcases i with i | j
    · exact IsFractionRing.lift_algebraMap _ _
    · induction j using Fin.lastCases with
      | last => simp [shift_variable_index, W, hc', period_scalar_of_rank_data_1]
      | cast j => simp [shift_variable_index, W, hc', period_scalar_of_rank_data_1]
  rw [aeval_rename, wed_100, ← map_aeval_int (algebraMap (matrix_index_family_3 g) (period_scalar_algebra g))]
  convert map_zero (algebraMap (matrix_index_family_3 g) (period_scalar_algebra g))
  refine Subtype.ext (funext fun x => ?_)
  change w_arith.AnalyticHypotheses.holomorphic_subalgebra.value_1 x (aeval W P) = 0
  rw [map_aeval_int]
  convert hP ((x.1 (.inl none), x.1 (.inr none)), matrix_of_coordinates (fun t => x.1 (.inl t)), fun j => x.1 (.inr (some j)))
    x.2 using 2
  congr 1
  funext i
  rcases i with i | j
  · exact theta_coordinate_apply M (f i) ⟨fun t => x.1 (.inl t), x.2⟩
  · change x.1 (.inr none) * theta_partial_derivative 0 M _ _ (c' j) = _
    simp only [Sum.elim_inr, theta_value_eq_zero_shift, one_smul]

end w_arith.AbelianHeights_1.PolynomialRelations_11
