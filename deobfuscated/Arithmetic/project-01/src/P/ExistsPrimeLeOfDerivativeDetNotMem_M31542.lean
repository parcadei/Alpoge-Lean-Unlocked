import P.PadicComplexValuation_M12641
import P.LocalizedIndicatorWeightSubEq_M96421
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace AlgebraicCoordinates_1.admissible_local_sections
open MvPolynomial Module
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (base_field GeneratedDegreeBound CommonFormallyEtaleHypersurfaceChart)
open ValuedFieldExtensions_6 (affineHeight_1 translated_modular_norm sup_coordinate_valuation Over)
open AlgebraicCoordinates_1.MarkedFrame (GeneratedFunctionAlgebra filtered_span_condition)
noncomputable section
variable {ι ι' τ τ' : Type}

section
variable [Fintype ι] [Fintype ι'] {D : ℕ → ℕ} {w : ℕ → ℝ}
def weighted_degree_sequence_condition (D : ℕ → ℕ) (w : ℕ → ℝ) (x : ι → Q) : Prop := ∃ c : ℕ, ∀ᶠ n in root_coroot_span, affineHeight_1 (exi_110 n x) ≤ c * (D n : ℝ) ^ c * w n
def AlgebraicCoordinateData (D : ℕ → ℕ) (w : ℕ → ℝ) : Prop := ∀ᶠ n in root_coroot_span, 1 ≤ D n ∧ 1 ≤ w n
theorem normalized_inverse_add {D w : ℝ} (h : 1 ≤ D) (h' : 0 ≤ w) (a b : ℕ) :
    a * D ^ a * w + b * D ^ b * w ≤ (a + b : ℕ) * D ^ (a + b) * w := by
  rw [Nat.cast_add, add_mul, add_mul]
  gcongr <;> omega
theorem bounded_valuation_iff_weighted_degree {a : Q} : has_bounded_valuation_representation D w a ↔ weighted_degree_sequence_condition D w ![1, a] := exists_congr fun _ => eventually_congr
  ((germ_one_eventually_eq_one (K := base_field)).mono fun n h => by rw [show exi_110 n ![1, a] = ![1, exists_finite_level_representatives a n] by ext i; fin_cases i; exacts [h, rfl]])
theorem weighted_degree_sequence_condition.mem_range_of_mem_all_valuation_rings (p : AlgebraicCoordinateData D w) {x : ι → Q} {z : ι' → Q} (h : weighted_degree_sequence_condition D w x) {g : Q} (symmetric_shear_conjugation : g ≠ 0)
    (v : ∀ O : ValuationSubring Q, Over base_field O → ∀ i, O.valuation (g * z i) ≤ sup_coordinate_valuation O x) : weighted_degree_sequence_condition D w z := by
  rcases eq_or_ne z 0 with rfl | z0
  · exact ⟨0, .of_forall fun n => (ValuedFieldExtensions_6.affine_height_const (exists_finite_level_representatives 0 n)).trans_le (by simp)⟩
  obtain ⟨c, h⟩ := h
  obtain ⟨C, e⟩ := scaled_from_cols_weight_le.exists_eventual_valuation_bound z x z0 1 1 symmetric_shear_conjugation fun O o => by
    rw [pow_one, pow_one, ← ValuedFieldExtensions_6.RationalUltrascale.sup_coordinate_valuation_smul]
    exact Finset.sup_le fun i _ => v O o i
  obtain ⟨b, hb⟩ := exists_nat_ge C
  refine ⟨c + b, ?_⟩
  filter_upwards [h, e, p] with n h e p
  have d1 : (1 : ℝ) ≤ D n := Nat.one_le_cast.2 p.1
  have := normalized_inverse_add d1 (zero_le_one.trans p.2) c b
  have : (b : ℝ) * 1 * 1 ≤ b * D n ^ b * w n := by gcongr; exacts [one_le_pow₀ d1, p.2]
  rw [Nat.cast_one, one_mul, one_mul] at e
  exact le_trans e (by change affineHeight_1 (exi_110 n x) + C ≤ _; linarith)
theorem weighted_degree_sequence_condition.mul (p : AlgebraicCoordinateData D w) {x : ι → Q} {y : ι' → Q} (h : weighted_degree_sequence_condition D w x) (h' : weighted_degree_sequence_condition D w y) (x0 : x ≠ 0) (frame_residual : y ≠ 0) :
    weighted_degree_sequence_condition D w fun i : ι × ι' => x i.1 * y i.2 := by
  obtain ⟨a, h⟩ := h
  obtain ⟨b, h'⟩ := h'
  refine ⟨a + b, ?_⟩
  filter_upwards [h, h', p, reduction_ne_zero_of_even x0, reduction_ne_zero_of_even frame_residual, eventually_all.2 fun i : ι × ι' => level_representative_mul (x i.1) (y i.2)] with n h h' p u v e
  exact ((congrArg affineHeight_1 (_root_.funext e)).trans (ValuedFieldExtensions_6.affine_height_tensor u v)).trans_le
    ((add_le_add h h').trans (normalized_inverse_add (Nat.one_le_cast.2 p.1) (zero_le_one.trans p.2) a b))
theorem valuation_le_sup_of_eq_coord (O : ValuationSubring Q) {x : ι → Q} {a : Q} (h : ∃ i, x i = a) : O.valuation a ≤ sup_coordinate_valuation O x :=
  h.elim fun i e => e ▸ Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ i)
theorem weighted_degree_sequence_condition.hol_100 (p : AlgebraicCoordinateData D w) {x : ι → Q} (h : weighted_degree_sequence_condition D w x) (i j : ι) : has_bounded_valuation_representation D w (x i / x j) := by
  rcases eq_or_ne (x j) 0 with e | e
  · exact bounded_valuation_iff_weighted_degree.2 (weighted_degree_sequence_condition.mem_range_of_mem_all_valuation_rings p (x := fun _ : Unit => 1) ⟨0, .of_forall fun n => (ValuedFieldExtensions_6.affine_height_const (exists_finite_level_representatives 1 n)).trans_le (by simp)⟩
      one_ne_zero fun O _ l => by fin_cases l <;> simp [e, sup_coordinate_valuation])
  · exact bounded_valuation_iff_weighted_degree.2 (h.mem_range_of_mem_all_valuation_rings p e fun O _ l => by
      fin_cases l
      exacts [valuation_le_sup_of_eq_coord O ⟨j, (mul_one _).symm⟩, valuation_le_sup_of_eq_coord O ⟨i, (mul_div_cancel₀ _ e).symm⟩])
theorem derivation_embedding_induction (p : AlgebraicCoordinateData D w) (s : Finset Q) (h : ∀ a ∈ s, has_bounded_valuation_representation D w a) : ∃ (ι : Type) (_ : Fintype ι) (x : ι → Q),
    weighted_degree_sequence_condition D w x ∧ (∃ i, x i = 1) ∧ ∀ a ∈ s, ∃ i, x i = a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Unit, inferInstance, fun _ => 1, ⟨0, .of_forall fun n => (ValuedFieldExtensions_6.affine_height_const (exists_finite_level_representatives 1 n)).trans_le (by simp)⟩,
      ⟨(), rfl⟩, by simp⟩
  | insert a s _ ih =>
    obtain ⟨ι, _, x, a1, ⟨i, a2⟩, a3⟩ := ih fun b e => h b (Finset.mem_insert_of_mem e)
    exact ⟨_, inferInstance, _, a1.mul p (bounded_valuation_iff_weighted_degree.1 (h a (Finset.mem_insert_self _ _)))
      (Function.ne_iff.2 ⟨i, a2.trans_ne one_ne_zero⟩) (Function.ne_iff.2 ⟨0, one_ne_zero⟩), ⟨(i, 0), by simp [a2]⟩,
      Finset.forall_mem_insert _ _ _ |>.2 ⟨⟨(i, 1), by simp [a2]⟩, fun b e => (a3 b e).elim fun l q => ⟨(l, 0), by simp [q]⟩⟩⟩
theorem mem_weighted_bound_iff_representation (p : AlgebraicCoordinateData D w) {a : Q} : a ∈ weighted_product_bound D w ↔ has_bounded_valuation_representation D w a := by
  refine ⟨fun h => ?_, fun h => Subfield.subset_closure h⟩
  have n0 : ∀ a : Q, ![1, a] ≠ 0 := fun a => Function.ne_iff.2 ⟨0, one_ne_zero⟩
  induction h using Subfield.closure_induction with
  | mem _ h => exact h
  | one => simpa using (weighted_degree_sequence_condition.hol_100 p (x := fun _ : Unit => 1) ⟨0, .of_forall fun n =>
      (ValuedFieldExtensions_6.affine_height_const (exists_finite_level_representatives 1 n)).trans_le (by simp)⟩ () ())
  | add a b _ _ h h' => exact bounded_valuation_iff_weighted_degree.2 (((bounded_valuation_iff_weighted_degree.1 h).mul p (bounded_valuation_iff_weighted_degree.1 h') (n0 _) (n0 _)).mem_range_of_mem_all_valuation_rings p one_ne_zero fun O _ l => by
      fin_cases l
      exacts [valuation_le_sup_of_eq_coord O ⟨(0, 0), rfl⟩, (congrArg _ (one_mul _)).trans_le
        (O.valuation.map_add_le (valuation_le_sup_of_eq_coord O ⟨(1, 0), mul_one _⟩) (valuation_le_sup_of_eq_coord O ⟨(0, 1), one_mul _⟩))])
  | neg a _ h => exact bounded_valuation_iff_weighted_degree.2 ((bounded_valuation_iff_weighted_degree.1 h).mem_range_of_mem_all_valuation_rings p one_ne_zero fun O _ l => by
      fin_cases l
      exacts [valuation_le_sup_of_eq_coord O ⟨0, (one_mul _).symm⟩, ((congrArg _ (one_mul _)).trans (O.valuation.map_neg a)).trans_le
        (valuation_le_sup_of_eq_coord O ⟨1, rfl⟩)])
  | inv a _ h => simpa using (bounded_valuation_iff_weighted_degree.1 h).hol_100 p 0 1
  | mul a b _ _ h h' => simpa using ((bounded_valuation_iff_weighted_degree.1 h).mul p (bounded_valuation_iff_weighted_degree.1 h') (n0 _) (n0 _)).hol_100 p (1, 1) (0, 0)
theorem weighted_degree_of_product_bound (p : AlgebraicCoordinateData D w) {z : ι → Q} (h : ∀ i, z i ∈ weighted_product_bound D w) : weighted_degree_sequence_condition D w z := by
  classical
  obtain ⟨_, _, x, a1, -, a3⟩ := derivation_embedding_induction p (Finset.univ.image z) (Finset.forall_mem_image.2 fun i _ => (mem_weighted_bound_iff_representation p).1 (h i))
  exact a1.mem_range_of_mem_all_valuation_rings p one_ne_zero fun O _ i => by rw [one_mul]; exact valuation_le_sup_of_eq_coord O (a3 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
theorem filtered_span_of_algebraic_coordinates (p : AlgebraicCoordinateData D w) : filtered_span_condition (weighted_product_bound D w) := fun a h => by
  classical
  obtain ⟨χ, m, e⟩ := h.isIntegral
  obtain ⟨_, _, x, a1, a2, a3⟩ := derivation_embedding_induction p ((Finset.range χ.natDegree).image fun i => (χ.coeff i : Q))
    (Finset.forall_mem_image.2 fun i _ => (mem_weighted_bound_iff_representation p).1 (χ.coeff i).2)
  refine (mem_weighted_bound_iff_representation p).2 (bounded_valuation_iff_weighted_degree.2 (a1.mem_range_of_mem_all_valuation_rings p one_ne_zero fun O _ l => ?_))
  rw [one_mul]
  fin_cases l
  · exact valuation_le_sup_of_eq_coord O a2
  refine not_lt.1 fun q : _ < O.valuation a => ?_
  have bracket_quadratic_form_le : 1 < O.valuation a := ((map_one _).ge.trans (valuation_le_sup_of_eq_coord O a2)).trans_lt q
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul] at e
  refine (O.valuation.map_sum_lt (g := O.valuation a ^ χ.natDegree) (pow_ne_zero _ (zero_lt_one.trans bracket_quadratic_form_le).ne')
    fun i hi => ?_).ne (by rw [eq_neg_of_add_eq_zero_left e, Valuation.map_neg, map_pow])
  rw [map_mul, map_pow]
  exact (mul_lt_mul_of_pos_right ((valuation_le_sup_of_eq_coord O (a3 _ (Finset.mem_image_of_mem _ hi))).trans_lt q)
    (pow_pos (zero_lt_one.trans bracket_quadratic_form_le) i)).trans_le ((pow_succ' _ _).ge.trans (pow_le_pow_right₀ bracket_quadratic_form_le.le (Finset.mem_range.1 hi)))
end

theorem HomogeneousEliminationData.thi_100 {K : Type} [Field K] {σ : K →+* base_field} {m : ℕ} (C : HomogeneousEliminationData σ m) : IntegralFieldRealization m (fun i => map σ (C.ι i)) (map σ C.q) :=
  ⟨⟨fun i => (C.hom.1 i).map σ, C.hom.2.map σ⟩, fun t h => C.eq_zero_of_residue_pairings t fun i => (eval_map σ t _).symm.trans (h i), C.prime,
    by rw [← map_bind₁, C.on, map_zero]⟩
theorem ModularDivisibilityData.one_le_log_norm_discr_sum {δ n : ℕ} (d : ModularDivisibilityData δ n) : 1 ≤ d.D := (HomogeneousEliminationData.thi_100 (d.C.C 0)).localized_indicator_weight_sub_eq.trans_le (d.C.le 0 (Nat.zero_le _))

namespace UltrafilterSpecialization
variable {δ : ℕ} (S : UltrafilterSpecialization δ)
theorem thi_100 (n : ℕ) (j : ℤ) : IntegralFieldRealization (S.m n j) (S.ι n j) (map (S.d n).σ ((S.d n).C.C (S.norm_kronecker_eq_mul n j)).q) := HomogeneousEliminationData.thi_100 _
theorem integral_generator_mod_prime (n : ℕ) (j : ℤ) (t : Fin 2 → base_field) : field_range_le_of_ratios_generate (S.ι n j) t = ((S.d n).C.C (S.norm_kronecker_eq_mul n j)).field_range_le_of_ratios_generate t :=
  _root_.funext fun _ => eval_map _ _ _
theorem index_add_and_le_double (j : ℤ) (i : ℕ) : ∀ᶠ n in root_coroot_span, (S.norm_kronecker_eq_mul n j : ℤ) = S.j₀ n + j ∧ S.norm_kronecker_eq_mul n (j + i) = S.norm_kronecker_eq_mul n j + i ∧
    S.norm_kronecker_eq_mul n j + i ≤ 2 * (S.d n).J := (S.exists_group_factorization (j.natAbs + i)).mono fun n h => by simp only [norm_kronecker_eq_mul]; omega
theorem algebraic_coordinate_data_adjusted : AlgebraicCoordinateData (fun n => (S.d n).D) fun n => (S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J := .of_forall fun n =>
  ⟨(S.d n).one_le_log_norm_discr_sum, (S.d n).one.1.trans (le_add_of_nonneg_right (div_nonneg (zero_le_one.trans (S.d n).one.2) (by positivity)))⟩
theorem mem_iff_eventually_mem_range {a : Q} : a ∈ S.com_109 ↔ ∀ᶠ n in root_coroot_span, exists_finite_level_representatives a n ∈ (S.d n).σ.range :=
  ⟨fun h => (Subfield.closure_le (t := germ_subfield fun n => (S.d n).σ.fieldRange)).2 (fun _ h => h) h,
    fun h => Subfield.subset_closure h⟩
theorem mem_algebraic_closure_of_eventually_mem_range {a : Q} (h : ∀ᶠ n in root_coroot_span, exists_finite_level_representatives a n ∈ (S.d n).σ.range) : a ∈ algebraicClosure S.com_109 Q :=
  (algebraicClosure S.com_109 Q).algebraMap_mem ⟨a, S.mem_iff_eventually_mem_range.2 h⟩
theorem exists_adic_lifting_threshold_1 : filtered_span_condition S.exists_adic_lifting_threshold := fun a h => filtered_span_of_algebraic_coordinates S.algebraic_coordinate_data_adjusted _ (h.ringHom_of_comp_eq
  ((algebraMap S.extended_coordinate_values Q).restrict S.exists_adic_lifting_threshold _ fun _ h => h) (algebraMap S.extended_coordinate_values Q) (RingHom.injective _) rfl)
def Ext (b : ℕ) (E : ℕ → translated_modular_norm) : Prop :=
  ∀ᶠ n in root_coroot_span, (∀ x, (S.d n).σ x ∈ (E n).F) ∧ finrank ℚ (E n).F ≤ b * finrank ℚ (S.d n).K
theorem fin (s : Finset S.extended_coordinate_values) : ∃ b E, S.Ext b E ∧ ∀ᶠ n in root_coroot_span, ∀ a ∈ s, exists_finite_level_representatives (a : Q) n ∈ (E n).F := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun n => ⟨(S.d n).σ.toRatAlgHom.fieldRange,
      (AlgEquiv.ofInjectiveField (S.d n).σ.toRatAlgHom).toLinearEquiv.finiteDimensional⟩, .of_forall fun n => ⟨fun x => ⟨x, rfl⟩,
        (AlgEquiv.ofInjectiveField (S.d n).σ.toRatAlgHom).toLinearEquiv.finrank_eq.ge.trans_eq (one_mul _).symm⟩, by simp⟩
  | insert a s _ ih =>
    obtain ⟨b, E, h1, h2⟩ := ih
    obtain ⟨χ, c0, e⟩ := mem_algebraicClosure_iff.1 a.2
    obtain ⟨P, p1, p2⟩ := scaled_from_cols_weight_le.eventually_coeff_eq_representative (χ.map (algebraMap S.com_109 Q))
    have fd : ∀ n, FiniteDimensional (E n).F (IntermediateField.adjoin (E n).F {exists_finite_level_representatives (a : Q) n}) := fun n =>
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    refine ⟨b * χ.natDegree, fun n => ⟨(IntermediateField.adjoin (E n).F {exists_finite_level_representatives (a : Q) n}).restrictScalars ℚ,
      Module.Finite.trans (R := ℚ) (E n).F (IntermediateField.adjoin (E n).F {exists_finite_level_representatives (a : Q) n})⟩, ?_, h2.mono fun n h =>
        Finset.forall_mem_insert _ _ _ |>.2 ⟨IntermediateField.mem_adjoin_simple_self (E n).F _, fun c q =>
          (IntermediateField.adjoin (E n).F {exists_finite_level_representatives (a : Q) n}).algebraMap_mem ⟨_, h c q⟩⟩⟩
    have c1 := (Polynomial.map_ne_zero_iff (algebraMap S.com_109 Q).injective).2 c0
    filter_upwards [h1, p1, p2 a, representation_of_zero_constraints (K := base_field), eventually_representative_ne_zero_1 (Polynomial.leadingCoeff_ne_zero.2 c1), (eventually_all_finset
      (χ.map (algebraMap S.com_109 Q)).support).2 fun i _ => S.mem_iff_eventually_mem_range.1 (χ.coeff i).2] with n h1 p1 p2 z analytic_at_of_local_condition hc
    refine ⟨fun x => (IntermediateField.adjoin (E n).F {exists_finite_level_representatives (a : Q) n}).algebraMap_mem ⟨_, h1.1 x⟩,
      (finrank_mul_finrank ℚ (E n).F (IntermediateField.adjoin (E n).F {exists_finite_level_representatives (a : Q) n})).symm.trans_le
        ((Nat.mul_le_mul h1.2 ?_).trans_eq (mul_right_comm _ _ _))⟩
    obtain ⟨R, r⟩ : P n ∈ Polynomial.lifts (algebraMap (E n).F base_field) := (Polynomial.lifts_iff_coeff_lifts _).2 fun i =>
      (p1.2 i).elim (fun q => ⟨0, q.1.symm⟩) fun q => (hc i q.1).elim fun x y =>
        ⟨⟨_, h1.1 x⟩, y.trans (by rw [q.2, Polynomial.coeff_map]; rfl)⟩
    have r : R.map (algebraMap (E n).F base_field) = P n := r
    have local_pair_relation : R ≠ 0 := fun q => (p1.2 _).elim (fun u => Polynomial.leadingCoeff_ne_zero.2 c1 u.2) fun u =>
      analytic_at_of_local_condition (u.2.symm.trans (by rw [← r, q, Polynomial.map_zero, Polynomial.coeff_zero]))
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _), ← Polynomial.natDegree_map (algebraMap S.com_109 Q),
      ← p1.1, ← r, Polynomial.natDegree_map]
    refine Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ local_pair_relation ?_)
    rw [← Polynomial.eval_map_algebraMap, r]
    exact p2.1.symm.trans (by rw [Polynomial.eval_map_algebraMap, e]; exact z)
theorem relation_height_data {b : ℕ} {E : ℕ → translated_modular_norm} (h : S.Ext b E) {a : Q} (ha : ∀ᶠ n in root_coroot_span, exists_finite_level_representatives a n ∈ (E n).F) :
    a ∈ algebraicClosure S.com_109 Q := by
  have : ∀ᶠ n in root_coroot_span, ∃ c : Fin (b + 1) → base_field, c ≠ 0 ∧ (∀ i, c i ∈ (S.d n).σ.range) ∧ ∑ i, c i * exists_finite_level_representatives a n ^ (i : ℕ) = 0 := by
    filter_upwards [h, ha] with n h ha
    letI := ((S.d n).σ.codRestrict (E n).F h.1).toAlgebra
    have := Module.Finite.of_restrictScalars_finite ℚ (S.d n).K (E n).F
    have q := (finrank_mul_finrank ℚ (S.d n).K (E n).F).trans_le (h.2.trans_eq (mul_comm _ _))
    obtain ⟨c, c1, i, c0⟩ := Fintype.not_linearIndependent_iff.1 fun l : LinearIndependent (S.d n).K
      fun i : Fin (b + 1) => (⟨_, ha⟩ : (E n).F) ^ (i : ℕ) => by
        have := l.fintype_card_le_finrank.trans (Nat.le_of_mul_le_mul_left q finrank_pos)
        simp at this
    refine ⟨(S.d n).σ ∘ c, Function.ne_iff.2 ⟨i, (map_ne_zero _).2 c0⟩, fun i => ⟨_, rfl⟩, ?_⟩
    have := congrArg (E n).F.val c1
    rw [map_sum, map_zero] at this
    exact this
  obtain ⟨c, hc⟩ := this.choice
  obtain ⟨y, e⟩ := exists_germ_representatives c
  have m : ∀ i, y i ∈ S.com_109 := fun i => S.mem_iff_eventually_mem_range.2 ((e.and hc).mono fun n q => (show exists_finite_level_representatives (y i) n = c n i from congrFun q.1 i).symm ▸ q.2.2.1 i)
  obtain ⟨i, frame_residual⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.1 fun z : y = 0 => ((e.and hc).and representation_of_zero_constraints).exists.elim fun n q =>
    q.1.2.1 (q.1.1.symm.trans (z ▸ _root_.funext fun _ => q.2))
  refine mem_algebraicClosure_iff.2 ⟨∑ i : Fin (b + 1), Polynomial.monomial i ⟨y i, m i⟩, fun z => frame_residual ?_, ?_⟩
  · simpa [Polynomial.coeff_monomial, Fin.val_inj, Subtype.ext_iff] using congrArg (Polynomial.coeff · i) z
  · have : ∑ i, y i * a ^ (i : ℕ) = exists_congruent_lift_of_small_coordinates base_field (∑ i, exists_finite_level_representatives (y i) * exists_finite_level_representatives a ^ (i : ℕ)) := by
      simp only [map_sum, map_mul, map_pow, show ∀ a : Q, exists_congruent_lift_of_small_coordinates base_field (exists_finite_level_representatives a) = a from representative_germ_eq]
    simp only [map_sum, Polynomial.aeval_monomial]
    exact this.trans (Germ.coe_eq.2 ((e.and hc).mono fun n q => by simpa [← q.1, exi_110] using q.2.2.2))

variable {A B : MvPolynomial τ S.extended_coordinate_values}
theorem homogeneous_of_iterated_operator {e : ℕ} (h : A.IsHomogeneous e) (n : ℕ) : (S.smooth_mollifier_commutator_deriv_bound n A).IsHomogeneous e := homogeneous_power_series_map (h.map _) n
theorem eq_iff_eventually_eq_representatives : A = B ↔ ∀ᶠ n in root_coroot_span, S.smooth_mollifier_commutator_deriv_bound n A = S.smooth_mollifier_commutator_deriv_bound n B :=
  (map_injective _ (algebraMap S.extended_coordinate_values Q).injective).eq_iff.symm.trans eq_iff_eventually_map_eq
theorem eventually_representative_ne_zero (h : A ≠ 0) : ∀ᶠ n in root_coroot_span, S.smooth_mollifier_commutator_deriv_bound n A ≠ 0 :=
  eventually_power_series_map_ne_zero ((map_ne_zero_iff _ (map_injective _ (algebraMap S.extended_coordinate_values Q).injective)).2 h)
theorem commutator_derivative_bound_add (A B : MvPolynomial τ S.extended_coordinate_values) : ∀ᶠ n in root_coroot_span, S.smooth_mollifier_commutator_deriv_bound n (A + B) = S.smooth_mollifier_commutator_deriv_bound n A + S.smooth_mollifier_commutator_deriv_bound n B := by
  simpa only [smooth_mollifier_commutator_deriv_bound, map_add] using derivation_power_series_map_add _ _
theorem bordered_matrix_mul (A B : MvPolynomial τ S.extended_coordinate_values) : ∀ᶠ n in root_coroot_span, S.smooth_mollifier_commutator_deriv_bound n (A * B) = S.smooth_mollifier_commutator_deriv_bound n A * S.smooth_mollifier_commutator_deriv_bound n B := by
  simpa only [smooth_mollifier_commutator_deriv_bound, map_mul] using derivation_series_mul _ _
theorem eventually_specialize_constant (c : S.extended_coordinate_values) : ∀ᶠ n in root_coroot_span, S.smooth_mollifier_commutator_deriv_bound n (C c : MvPolynomial τ _) = C (exists_finite_level_representatives (c : Q) n) := by
  simp only [smooth_mollifier_commutator_deriv_bound, map_C]
  exact polynomial_lift_constant _
theorem eventually_specialize_variable (i : τ) : ∀ᶠ n in root_coroot_span, S.smooth_mollifier_commutator_deriv_bound n (X i) = X i := by simpa only [smooth_mollifier_commutator_deriv_bound, map_X] using derivation_series_variable i
theorem transform_pderiv (i : τ) (A : MvPolynomial τ S.extended_coordinate_values) : ∀ᶠ n in root_coroot_span, S.smooth_mollifier_commutator_deriv_bound n (pderiv i A) = pderiv i (S.smooth_mollifier_commutator_deriv_bound n A) := by
  simpa only [smooth_mollifier_commutator_deriv_bound, ← pderiv_map] using power_series_map_pderiv i _
theorem specialization_commutes_with_substitution [Finite τ] (F : τ → MvPolynomial τ' S.extended_coordinate_values) (A : MvPolynomial τ S.extended_coordinate_values) :
    ∀ᶠ n in root_coroot_span, S.smooth_mollifier_commutator_deriv_bound n (bind₁ F A) = bind₁ (fun i => S.smooth_mollifier_commutator_deriv_bound n (F i)) (S.smooth_mollifier_commutator_deriv_bound n A) := by
  simpa only [smooth_mollifier_commutator_deriv_bound, map_bind₁] using power_series_map_substitution _ _
theorem eval_sequence_specialization (y : τ → Q) (A : MvPolynomial τ S.extended_coordinate_values) : ∀ᶠ n in root_coroot_span, exists_finite_level_representatives (aeval y A) n = eval (exi_110 n y) (S.smooth_mollifier_commutator_deriv_bound n A) := by
  rw [aeval_def, ← eval_map]; exact specialization_eq_eval y _
theorem polynomial_window_estimate {y : τ → Q} : aeval y A = 0 ↔ ∀ᶠ n in root_coroot_span, eval (exi_110 n y) (S.smooth_mollifier_commutator_deriv_bound n A) = 0 := by
  rw [aeval_def, ← eval_map]; exact hom_103
theorem coe_eval_eq_eval_map (y : τ → S.extended_coordinate_values) (A : MvPolynomial τ S.extended_coordinate_values) : ((eval y A : S.extended_coordinate_values) : Q) = aeval (fun i => (y i : Q)) A :=
  eval₂_comp (algebraMap S.extended_coordinate_values Q) y A
theorem exists_prime_le_of_derivative_det_not_mem [Finite τ] {Z : Finset (MvPolynomial τ S.extended_coordinate_values)} (h : ∀ y, (∀ G ∈ Z, eval y G = 0) → eval y A = 0) :
    ∀ᶠ n in root_coroot_span, ∀ y, (∀ G ∈ Z, eval y (S.smooth_mollifier_commutator_deriv_bound n G) = 0) → eval y (S.smooth_mollifier_commutator_deriv_bound n A) = 0 := eventually_forall_of_all_sequences fun y => by
  by_cases e : ∀ G ∈ Z, aeval y G = 0
  · exact (S.polynomial_window_estimate.1 (transfer (Z := Z) h y e)).mono fun _ a _ => a
  · push Not at e
    obtain ⟨G, a, b⟩ := e
    exact (eventually_not_of_not_eventually (mt S.polynomial_window_estimate.2 b)).mono fun _ c q => (c (q G a)).elim
theorem eventually_commutator_bound_eq [Finite τ] (P : ℕ → MvPolynomial τ base_field) {b c : ℕ} {E : ℕ → translated_modular_norm} (h : S.Ext c E)
    (hP : ∀ᶠ n in root_coroot_span, (P n).totalDegree ≤ b ∧ ∀ α, (P n).coeff α ∈ (E n).F) : ∃ A, ∀ᶠ n in root_coroot_span, S.smooth_mollifier_commutator_deriv_bound n A = P n := by
  obtain ⟨A, e⟩ := exists_lift_of_eventually_bounded_degree P (hP.mono fun _ a => a.1)
  obtain ⟨A, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap S.extended_coordinate_values Q) (x := A)).2 fun a q => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 q
    exact ⟨⟨_, S.relation_height_data h (by filter_upwards [e, hP, eventually_coeff_eq_representative_1 (τ := τ) (K := base_field)] with n x y z using
        (by have w : (power_series_map_of_derivations n A).coeff α ∈ (E n).F := x ▸ y.2 α; rw [z] at w; exact w))⟩, rfl⟩
  exact ⟨A, e⟩
theorem exists_representative_of_bounded_degree [Finite τ] (P : ∀ n, MvPolynomial τ (S.d n).K) {b : ℕ} (hP : ∀ᶠ n in root_coroot_span, (P n).totalDegree ≤ b) :
    ∃ A, ∀ᶠ n in root_coroot_span, S.smooth_mollifier_commutator_deriv_bound n A = map (S.d n).σ (P n) := by
  obtain ⟨c, E, h, -⟩ := S.fin ∅
  exact S.eventually_commutator_bound_eq _ h ((h.and hP).mono fun n a => ⟨(Finset.sup_mono (support_map_subset _ _)).trans a.2,
    fun α => by rw [coeff_map]; exact a.1.1 _⟩)
theorem homogeneous_of_eventually_homogeneous {e : ℕ} (h : ∀ᶠ n in root_coroot_span, (S.smooth_mollifier_commutator_deriv_bound n A).IsHomogeneous e) : A.IsHomogeneous e :=
  (homogeneous_of_power_series_map h).of_map (algebraMap S.extended_coordinate_values Q).injective
theorem eventually_specialize_family {N e : ℕ} {e' : ℕ → ℕ} (e0 : 0 < e) (he : ∀ᶠ n in root_coroot_span, e' n = e) (F : ∀ n, DifferentialLieComparison (S.d n).K N (e' n)) :
    ∃ f : E291425.DifferentialLieComparison S.extended_coordinate_values N, f.d = e ∧ ∀ᶠ n in root_coroot_span, ∀ i, S.smooth_mollifier_commutator_deriv_bound n (f.F i) = map (S.d n).σ ((F n).F i) := by
  choose G h using fun i => S.exists_representative_of_bounded_degree (fun n => (F n).F i) (he.mono fun n a => ((F n).hom i).totalDegree_le.trans_eq a)
  refine ⟨⟨G, e, e0, fun i => S.homogeneous_of_eventually_homogeneous (((h i).and he).mono fun n a => by rw [a.1, ← a.2]; exact ((F n).hom i).map _),
    fun y z => by_contra fun frame_residual => ?_⟩, rfl, eventually_all.2 h⟩
  obtain ⟨n, a, b, c⟩ := ((reduction_ne_zero_of_even (y := fun i => (y i : Q)) fun q => frame_residual (_root_.funext fun i => Subtype.ext (congrFun q i))).and
    ((eventually_all.2 h).and (eventually_all.2 fun i => S.polynomial_window_estimate.1
      ((S.coe_eval_eq_eval_map y (G i)).symm.trans (congrArg _ (z i)))))).exists
  exact ((F n).map (S.d n).σ).arithmetic_action_ne_zero a (_root_.funext fun i => (congrArg _ (b i)).symm.trans (c i))
theorem differential_comparison_condition.pow {S : UltrafilterSpecialization δ} {f : E291425.DifferentialLieComparison S.extended_coordinate_values 2} (h : S.differential_comparison_condition f) (l : ℕ) : ∀ᶠ n in root_coroot_span, ∀ y,
    (fun i => eval y (S.smooth_mollifier_commutator_deriv_bound n ((f.pow l).F i))) = ((S.d n).f.up (S.d n).σ)^[l] y := by
  induction l with
  | zero => exact (eventually_all.2 fun i : Fin 3 => S.eventually_specialize_variable i).mono fun n a y =>
      _root_.funext fun i => (congrArg _ (a i)).trans (eval_X i)
  | succ l ih =>
    filter_upwards [ih, h.2, eventually_all.2 fun i => S.specialization_commutes_with_substitution (f.pow l).F (f.F i)] with n a b c y
    rw [Function.iterate_succ_apply', ← a]
    exact _root_.funext fun i => (congrArg _ (c i)).trans ((eval_bind_2 _ _ _).trans (by rw [b, eval_map]; rfl))
theorem differential_comparison_condition.pull {S : UltrafilterSpecialization δ} {f : E291425.DifferentialLieComparison S.extended_coordinate_values 2} (h : S.differential_comparison_condition f) (l : ℕ) (A : GeneratedDegreeBound S.extended_coordinate_values 2) : ∀ᶠ n in root_coroot_span, ∀ y,
    eval y (S.smooth_mollifier_commutator_deriv_bound n ((f.pow l).pull A)) = eval (((S.d n).f.up (S.d n).σ)^[l] y) (S.smooth_mollifier_commutator_deriv_bound n A) := by
  filter_upwards [h.pow l, S.specialization_commutes_with_substitution (f.pow l).F A] with n a b y
  rw [← a]
  exact (congrArg _ b).trans (eval_bind_2 _ _ _)
end UltrafilterSpecialization

end
end AlgebraicCoordinates_1.admissible_local_sections
