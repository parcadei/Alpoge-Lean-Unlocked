module
public import P.RationalEvalOfProjectiveValuation_M45519
public import P.FiniteDerivationApply_M13118
public import P.AevalSpecialise_M69208
public import P.FgAdjoinAndIsTranscendenceBasis_M56140

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.nonarchimedean_place_bound
open MvPolynomial w_arith.V.EffectiveForm_1

private theorem alg_of_size_one_of_nat_abs_le {τ K : Type} [CommRing K] (y : τ → K) (c : ℤ) (hc : c.natAbs ≤ 2) :
    Alg_102 2 y (c : K) := by
  refine ⟨X none - C c, fun h => ?_, (degree_coeff_bound_variable _).fg_adjoin_and_is_transcendence_basis (bounded_int_const c (by simpa using hc)), by simp⟩
  have := congrArg (eval fun _ => c + 1) h
  simp at this

private theorem aeval_mem_of_integral_coeffs {σ K : Type} [Field K] [CharZero K] (F : IntermediateField ℚ K) (w : σ → K)
    (hw : ∀ i, w i ∈ F) (P : MvPolynomial σ ℤ) : aeval w P ∈ F := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hw i)

private theorem exists_filtered_section_pair {G : ℕ → ℕ} (hG : Pol_100.pol_104 G) (hG' : Num_100 G) {κ τ Ω₁ : Type} [Fintype κ]
    [Fintype τ] [Field Ω₁] [CharZero Ω₁] (u : κ → Ω₁) {y : τ → Ω₁} (hy : AlgebraicIndependent ℚ y) {m : ℕ}
    (hcard : Fintype.card κ + Fintype.card τ ≤ m) (hsize : ∀ j, Alg_102 m y (u j)) :
    ∃ T₀ : Finset κ, AlgebraicIndependent ℚ (fun t : T₀ => u t) ∧
      (∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => u t)) (u j)) ∧
      ∀ j, Alg_102 (G m) (fun t : T₀ => u t) (u j) := by
  classical
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun T : Finset κ => AlgebraicIndepOn ℚ u (T : Set κ))
    Finset.card ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [Finset.coe_empty]; exact algebraicIndependent_empty_type⟩⟩
  have hTi : AlgebraicIndepOn ℚ u (T : Set κ) := (Finset.mem_filter.1 hT).2
  have halg : ∀ j ∉ T, IsAlgebraic (Algebra.adjoin ℚ (Set.range fun t : T => u t)) (u j) := by
    intro j hj
    by_contra trace_bound_of_entry_bounds
    have h_mem_1598 : AlgebraicIndepOn ℚ u (insert j (T : Set κ)) := hTi.insert (by rwa [Set.image_eq_range])
    have := hmax (insert j T) (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using h_mem_1598⟩)
    rw [Finset.card_insert_of_notMem hj] at this
    omega
  refine ⟨T, hTi, fun j => ?_, fun j => ?_⟩
  · by_cases hj : j ∈ T
    · exact isAlgebraic_algebraMap
        (⟨u j, IntermediateField.subset_adjoin ℚ _ ⟨⟨j, hj⟩, rfl⟩⟩ :
          IntermediateField.adjoin ℚ (Set.range fun t : T => u t))
    · exact (halg j hj).tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ _)
  · by_cases hj : j ∈ T
    · refine ⟨X none - X (some ⟨j, hj⟩), sub_ne_zero.2 fun h => by simpa using X_injective h, ?_, by simp⟩
      exact ((degree_coeff_bound_variable _).fg_adjoin_and_is_transcendence_basis (degree_coeff_bound_variable _)).mono (hG'.add_two_le_majorant_1 m |>.trans' (by omega))
    · refine hG { K := Ω₁, τ := τ, y := y, indep := hy } m (Option T) _
        ⟨show Fintype.card τ ≤ m by omega, ?_, fun o => ?_⟩ fun hind => ?_
      · have h2 : T ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ T, fun h => hj (h ▸ Finset.mem_univ j)⟩
        have := Finset.card_lt_card h2
        rw [Finset.card_univ] at this
        simp only [Fintype.card_option, Fintype.card_coe]
        omega
      · rcases o with _ | t
        · exact hsize j
        · exact hsize t
      · exact (AlgebraicIndependent.option_iff.1 hind).2 (halg j hj)

private theorem exists_integral_trace_denominator (S : SmoothHomogeneousPresentation) {κ Ω₁ : Type} [DecidableEq κ] [Field Ω₁] [CharZero Ω₁] [Algebra S.E Ω₁] (u : κ → Ω₁)
    {T₀ : Finset κ} (hind : AlgebraicIndependent ℚ (fun t : T₀ => u t)) (t : T₀) :
    ∃ D : Derivation S.E Ω₁ Ω₁, (∀ t' : T₀, D (u t') = if t = t' then 1 else 0) ∧ ∀ x ∈ gen u, D x ∈ gen u := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hF : ∀ j, u j ∈ gen u := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have h_loc_15290 : AlgebraicIndependent ℚ (fun t : T₀ => (⟨u t, hF t⟩ : gen u)) :=
    AlgebraicIndependent.of_comp (gen u).val hind
  obtain ⟨D₀, h_loc_8654⟩ := IntegralExtensions_2.exists_derivation_of_algebraic_independent (K := gen u) h_loc_15290
    fun t' => if t = t' then (1 : gen u) else 0
  obtain ⟨D, hD⟩ := IntegralExtensions_2.exists_derivation_extension_of_char_zero (K := Ω₁) D₀
  have hE : ∀ e : S.E, D (algebraMap S.E Ω₁ e) = 0 := fun e =>
    IntegralExtensions_2.derivation_zero_of_algebraic_3 D (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  obtain ⟨v, wed_100⟩ := IntegralExtensions_2.specialization_comparison D hE
  refine ⟨v, fun t' => ?_, fun x hx => ?_⟩
  · rw [wed_100]
    have h := hD ⟨u t', hF t'⟩
    rw [h_loc_8654] at h
    simp only [IntermediateField.algebraMap_apply] at h
    rw [h]
    split_ifs <;> simp
  · rw [wed_100]
    have h := hD ⟨x, hx⟩
    simp only [IntermediateField.algebraMap_apply] at h
    rw [h]
    exact (D₀ _).2

private theorem sum_smul_derivation_apply_1 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type} (s : Finset ι)
    (c : ι → A) (D : ι → Derivation R A A) (x : A) : (∑ t ∈ s, c t • D t) x = ∑ t ∈ s, c t * D t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]

private theorem smooth_presentation_descent (S : SmoothHomogeneousPresentation) {κ Ω₁ : Type} [DecidableEq κ] [Field Ω₁] [CharZero Ω₁] [Algebra S.E Ω₁] (u : κ → Ω₁)
    {T₀ : Finset κ} (halg : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => u t)) (u j))
    (IsHypersurfacePresentation : T₀ → Derivation S.E Ω₁ Ω₁) (h_loc_9617 : ∀ t t' : T₀, IsHypersurfacePresentation t (u t') = if t = t' then 1 else 0)
    (D : Derivation S.E Ω₁ Ω₁) (j : κ) : D (u j) = ∑ t : T₀, D (u t) * IsHypersurfacePresentation t (u j) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have h := IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin ((D - ∑ t : T₀, D (u t) • IsHypersurfacePresentation t).restrictScalars ℚ)
    (S := Set.range fun t : T₀ => u t) ?_ (halg j)
  · rw [Derivation.coe_restrictScalars, Derivation.sub_apply, sum_smul_derivation_apply_1, sub_eq_zero] at h
    exact h
  · rintro _ ⟨t', rfl⟩
    rw [Derivation.coe_restrictScalars, Derivation.sub_apply, sum_smul_derivation_apply_1, sub_eq_zero]
    simp [h_loc_9617]

private theorem homogeneous_coordinate_size_bound (S : SmoothHomogeneousPresentation) {g : ℕ} {θ : S.k} (hc : ∀ a b l, Sized_1 g θ (S.ω.c a b l))
    (hr : S.r + 1 ≤ g) (h_le_6218 : S.ω.g ≤ g) {κ Ω₁ : Type} [Field Ω₁] [Algebra S.k Ω₁] (u : κ → Ω₁) (h_arg_796 : κ)
    (h_loc_13101 : u h_arg_796 = algebraMap S.k Ω₁ θ) {p : ℕ} (h_arg_1093 : Fin p → Fin S.ω.g → κ) (o : Fin (S.r + 1))
    (sl : Fin (S.r + 1) → κ) (b : Fin p) :
    ∃ P : MvPolynomial (κ ⊕ κ) ℤ, Bounded_1 (3 * g + 3) P ∧ ∀ d : κ → Ω₁,
      ∑ a, u (h_arg_1093 b a) * ∑ l, aeval (fun l => u (sl l)) (S.ω.c a o l) * d (sl l) = aeval (Sum.elim u d) P := by
  classical
  choose q hq h_loc_5649 using hc
  let f : Option (Fin (S.r + 1)) → κ ⊕ κ := fun o' => o'.elim (Sum.inl h_arg_796) fun l => Sum.inl (sl l)
  refine ⟨∑ a, X (Sum.inl (h_arg_1093 b a)) * ∑ l, rename f (q a o l) * X (Sum.inr (sl l)), ?_, fun d => ?_⟩
  · have h1 : ∀ a, Bounded_1 (1 + (g + 1 + (S.r + 1)))
        (X (Sum.inl (h_arg_1093 b a)) * ∑ l, rename f (q a o l) * X (Sum.inr (sl l)) : MvPolynomial (κ ⊕ κ) ℤ) := by
      intro a
      have := Bounded_1.pol_100 Finset.univ (fun l => rename f (q a o l) * X (Sum.inr (sl l)))
        fun l _ => ((hq a o l).rename f).mul (degree_coeff_bound_variable _)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact (degree_coeff_bound_variable _).mul this
    have := Bounded_1.pol_100 Finset.univ _ fun a _ => h1 a
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this.mono (by omega)
  · simp only [map_sum, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, aeval_rename]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    rw [← h_loc_5649 a o l, GeneratedCotangent_1.aeval_specialize_none θ (q a o l) (Sum.elim u d ∘ f) (by simp [f, h_loc_13101])]
    rfl

theorem homogeneous_presentation_growth_bound {G : ℕ → ℕ} (hG : Num_100 G) (hT : GrowthDualityHypotheses G) (S : SmoothHomogeneousPresentation) {g : ℕ} {θ : S.k}
    (hS : S.homogeneous_chart_data g θ) {Ω₁ : Type} [Field Ω₁] [CharZero Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁]
    [IsScalarTower S.k S.E Ω₁] {κ τ : Type} [Fintype κ] [Fintype τ] (u : κ → Ω₁) (y : τ → Ω₁)
    (hy : AlgebraicIndependent ℚ y) (m : ℕ) (hgm : g ≤ m) (hcard : Fintype.card κ + Fintype.card τ ≤ m)
    (hsize : ∀ j, Alg_102 m y (u j)) (h_arg_796 : κ) (h_loc_13101 : u h_arg_796 = algebraMap S.k Ω₁ θ) {n p : ℕ}
    (lam : Fin p → Fin S.ω.g → S.E) (h_arg_1093 : Fin p → Fin S.ω.g → κ)
    (h_arg_1407 : ∀ b a, u (h_arg_1093 b a) = algebraMap S.E Ω₁ (lam b a)) (o : Fin (S.r + 1))
    (WittCoordinateLift : Fin n → S.G.FieldValuedPoint Ω₁) (slice_intersection_dimension_bound : Fin n → Fin (S.r + 1) → κ)
    (h_loc_11712 : ∀ i, (WittCoordinateLift i).BaseChangeCompatibility fun l => u (slice_intersection_dimension_bound i l)) (ho : ∀ i, S.ω.projective_chart_condition_1 o fun l => u (slice_intersection_dimension_bound i l)) :
    ∃ (q : ℕ) (e : Fin q → Fin n × Fin p → Ω₁) (h_loc_7525 : Fin q → Fin n × Fin p),
      (∀ t, e t ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
        ∑ a, lam ib.2 a • S.point_derivation_coordinate D (WittCoordinateLift ib.1) a)) ∧
      (∀ t t', e t (h_loc_7525 t') = if t = t' then 1 else 0) ∧
      (∀ v ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
        ∑ a, lam ib.2 a • S.point_derivation_coordinate D (WittCoordinateLift ib.1) a), v = ∑ t, v (h_loc_7525 t) • e t) ∧
      ∀ t ib, ∃ A B : MvPolynomial κ ℤ, Bounded_1 (G^[20] m) A ∧ Bounded_1 (G^[20] m) B ∧ aeval u B ≠ 0 ∧
        aeval u B * e t ib = aeval u A := by
  classical
  obtain ⟨-, h_loc_22492, hlo_138, -, har_101, -, -, h_loc_4808, -⟩ := hT.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨_, hD, -⟩ := hS
  obtain ⟨T₀, hind, halg, log_height_le_of_size_bound⟩ := exists_filtered_section_pair hlo_138 hG u hy hcard hsize
  choose IsHypersurfacePresentation h_loc_9617 h_arg_3864 using exists_integral_trace_denominator S u hind
  have hT₀ : Fintype.card T₀ ≤ m := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T₀).trans (by omega)
  let B : FinitelyIndexedField := { K := Ω₁, τ := T₀, y := fun t : T₀ => u t, indep := hind }
  set vec : Derivation S.E Ω₁ Ω₁ → Fin n × Fin p → Ω₁ :=
    fun D ib => ∑ a, lam ib.2 a • S.point_derivation_coordinate D (WittCoordinateLift ib.1) a
  have h_loc_576 : ∀ D ib, vec D ib = ∑ a, u (h_arg_1093 ib.2 a) *
      ∑ l, aeval (fun l => u (slice_intersection_dimension_bound ib.1 l)) (S.ω.c a o l) * D (u (slice_intersection_dimension_bound ib.1 l)) := by
    intro D ib
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [growth_duality_valuation_bound.SubmoduleEstimates.point_derivation_coordinate_eq_value S (h_loc_11712 ib.1) (ho ib.1) D a, Algebra.smul_def, h_arg_1407]
    rfl
  have h_loc_22623 : ∀ D, vec D = ∑ t : T₀, D (u t) • vec (IsHypersurfacePresentation t) := by
    intro D
    funext ib
    rw [Finset.sum_apply, h_loc_576]
    simp only [Pi.smul_apply, smul_eq_mul, h_loc_576]
    calc ∑ a, u (h_arg_1093 ib.2 a) * ∑ l, aeval (fun l => u (slice_intersection_dimension_bound ib.1 l)) (S.ω.c a o l) * D (u (slice_intersection_dimension_bound ib.1 l))
        = ∑ a, u (h_arg_1093 ib.2 a) * ∑ l, aeval (fun l => u (slice_intersection_dimension_bound ib.1 l)) (S.ω.c a o l) *
            ∑ t : T₀, D (u t) * IsHypersurfacePresentation t (u (slice_intersection_dimension_bound ib.1 l)) := by
          refine Finset.sum_congr rfl fun a _ => congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
          rw [smooth_presentation_descent S u halg IsHypersurfacePresentation h_loc_9617 D]
      _ = _ := by
          simp only [Finset.mul_sum]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hlo_136 : Submodule.span Ω₁ (Set.range vec) = Submodule.span Ω₁ (Set.range fun t : T₀ => vec (IsHypersurfacePresentation t)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.range_subset_iff.2 fun t => ⟨IsHypersurfacePresentation t, rfl⟩))
    rintro _ ⟨D, rfl⟩
    rw [h_loc_22623 D]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have h_loc_11426 : ∀ j, Alg_102 (G (G m)) B.y (u j) := fun j => (log_height_le_of_size_bound j).mono (hG.weight_lt_of_boundary_bound _).le
  have h_loc_23465 : ∀ (t : T₀) j, Alg_102 (G (G m)) B.y (IsHypersurfacePresentation t (u j)) := by
    intro t j
    refine h_loc_4808 B (G m) ((IsHypersurfacePresentation t).restrictScalars ℚ) (u j) ⟨hT₀.trans (hG.le_iterate_of_growth 1 m), hT₀.trans (hG.le_iterate_of_growth 1 m),
      fun s => ?_⟩ (log_height_le_of_size_bound j)
    have h2 : 2 ≤ G m := (hG.add_two_le_majorant_1 m).trans' (by omega)
    change Alg_102 (G m) B.y (IsHypersurfacePresentation t (u s))
    rw [h_loc_9617]
    split_ifs
    · exact (by simpa using alg_of_size_one_of_nat_abs_le B.y 1 (by norm_num) : Alg_102 2 B.y (1 : Ω₁)).mono h2
    · exact (by simpa using alg_of_size_one_of_nat_abs_le B.y 0 (by norm_num) : Alg_102 2 B.y (0 : Ω₁)).mono h2
  have hW : ∀ (t : T₀) ib, vec (IsHypersurfacePresentation t) ib ∈ gen u ∧ Alg_102 (G^[3] m) B.y (vec (IsHypersurfacePresentation t) ib) := by
    intro t ib
    obtain ⟨P, hP, hPe⟩ := homogeneous_coordinate_size_bound S hD.2.2.2.2.2.2.2 hD.2.2.2.1 hD.2.2.2.2.2.1 u h_arg_796 h_loc_13101 h_arg_1093 o
      (slice_intersection_dimension_bound ib.1) ib.2
    have hx : vec (IsHypersurfacePresentation t) ib = aeval (Sum.elim u fun j => IsHypersurfacePresentation t (u j)) P := (h_loc_576 (IsHypersurfacePresentation t) ib).trans (hPe fun j => IsHypersurfacePresentation t (u j))
    have hmem : ∀ j, u j ∈ gen u := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
    refine ⟨hx ▸ aeval_mem_of_integral_coeffs _ _ (fun i => ?_) P, ?_⟩
    · rcases i with j | j
      · exact hmem j
      · exact h_arg_3864 t _ (hmem j)
    · have hPb : Bounded_1 (G (G m)) P := hP.mono (by
        have h1 := hG.2 m
        have h2 : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : G m ≤ G (G m) := (hG.weight_lt_of_boundary_bound _).le
        nlinarith)
      rw [hx, Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
      refine (h_loc_22492 B (G (G m)) (κ ⊕ κ)).1 (Sum.elim u fun j => IsHypersurfacePresentation t (u j)) _ (fun i => ?_) ⟨P, 1, hPb, bounded_of_variable_or_constant _, by simp, by simp⟩
      rcases i with j | j
      · exact h_loc_11426 j
      · exact h_loc_23465 t j
  let e' : Fin (Fintype.card (Fin n × Fin p)) ≃ Fin n × Fin p := (Fintype.equivFin _).symm
  let W : T₀ → Fin (Fintype.card (Fin n × Fin p)) → Ω₁ := fun t k => vec (IsHypersurfacePresentation t) (e' k)
  obtain ⟨q, e, σ, he, hδ, commuting_matrix_polynomial_relation⟩ := IntegralExtensions_2.exists_laurent_spanning_family (Submodule.span Ω₁ (Set.range W))
  obtain ⟨-, uniform_points_of_dehomogenization⟩ := growth_duality_valuation_bound.algebraic_independence_over_subfield hT.1 hG hind (m := G^[3] m) (gen u) W
    (hT₀.trans (hG.le_iterate_of_growth 3 m)) (fun t k => hW t (e' k)) e σ he hδ commuting_matrix_polynomial_relation
  let DefinableFormula : (Fin (Fintype.card (Fin n × Fin p)) → Ω₁) →ₗ[Ω₁] (Fin n × Fin p → Ω₁) := LinearMap.funLeft Ω₁ Ω₁ e'.symm
  let coordinate_expansion_condition : (Fin n × Fin p → Ω₁) →ₗ[Ω₁] (Fin (Fintype.card (Fin n × Fin p)) → Ω₁) := LinearMap.funLeft Ω₁ Ω₁ e'
  have h_loc_7397 : (Submodule.span Ω₁ (Set.range W)).map DefinableFormula = Submodule.span Ω₁ (Set.range vec) := by
    rw [hlo_136, Submodule.map_span, ← Set.range_comp]
    congr 2
    funext t ib
    simp [DefinableFormula, W, LinearMap.funLeft_apply]
  have h_loc_22913 : (Submodule.span Ω₁ (Set.range vec)).map coordinate_expansion_condition = Submodule.span Ω₁ (Set.range W) := by
    rw [hlo_136, Submodule.map_span, ← Set.range_comp]
    rfl
  refine ⟨q, fun s => DefinableFormula (e s), fun s => e' (σ s), fun s => ?_, fun s s' => ?_, fun v wed_100 => ?_, fun s ib => ?_⟩
  · rw [← h_loc_7397]
    exact Submodule.mem_map_of_mem (he s)
  · simpa [DefinableFormula, LinearMap.funLeft_apply] using hδ s s'
  · have hv' : coordinate_expansion_condition v ∈ Submodule.span Ω₁ (Set.range W) := h_loc_22913 ▸ Submodule.mem_map_of_mem wed_100
    funext ib
    have := congrFun (commuting_matrix_polynomial_relation _ hv') (e'.symm ib)
    simpa [coordinate_expansion_condition, DefinableFormula, LinearMap.funLeft_apply, Finset.sum_apply] using this
  · obtain ⟨hmem, hs⟩ := uniform_points_of_dehomogenization s (e'.symm ib)
    rw [← Function.iterate_add_apply] at hs
    obtain ⟨A, B', hA, hB, hB0, hAB⟩ := har_101 B (G^[3 + 3] m) κ u _
      ⟨hT₀.trans (hG.le_iterate_of_growth _ m), (Nat.le_of_add_right_le hcard).trans (hG.le_iterate_of_growth _ m),
        fun j => (log_height_le_of_size_bound j).mono (hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl)⟩ hs hmem
    have hb : G (G^[3 + 3] m) ≤ G^[20] m := by
      rw [← Function.iterate_succ_apply' G]
      exact hG.iterate_le_size_add_mul (by norm_num) le_rfl
    exact ⟨A, B', hA.mono hb, hB.mono hb, hB0, hAB⟩

end Corollaries_1.LogCotangent_1.nonarchimedean_place_bound
