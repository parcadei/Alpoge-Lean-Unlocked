import P.BoundedLocusMono_M14113
noncomputable section
namespace w_arith.EffectiveForm_1.PolynomialCoordinates_2
open w_arith.EffectiveForm_1 MvPolynomial SearchHeights_1 Encodable
open scoped Classical

variable {G : ℕ → ℕ}

theorem matrix_abs_value_const (L : FormulaComplexityBounds G) {Γ : AnalyticLocalSection} (p : Γ.P → Prop) : matrix_abs_value Γ fun π _ => p π :=
  ⟨fun _ => G 0, .const _, fun π => ⟨fun _ => p π, L.pure _ _ 0, fun _ _ _ => Iff.rfl⟩⟩

theorem matrix_absolute_value_not (hG : SublatticeShiftAndTailConditions G) (L : FormulaComplexityBounds G) {Γ : AnalyticLocalSection} {R : ∀ π, Γ.X π → Prop} (h : matrix_abs_value Γ R) :
    matrix_abs_value Γ fun π x => ¬R π x := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨fun π => G (c π), hG.comp hc, fun π => ?_⟩
  obtain ⟨R', d, e⟩ := h π
  exact ⟨fun y => ¬R' y, L.not _ _ _ d, fun x y r => not_congr (e x y r)⟩

theorem matrix_abs_value_and (hG : SublatticeShiftAndTailConditions G) (L : FormulaComplexityBounds G) {Γ : AnalyticLocalSection} {R S : ∀ π, Γ.X π → Prop} (h : matrix_abs_value Γ R) (h' : matrix_abs_value Γ S) :
    matrix_abs_value Γ fun π x => R π x ∧ S π x := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  refine ⟨fun π => G (max (c π) (c' π) + 2), hG.comp ((hc.max hc').add (.const 2)), fun π => ?_⟩
  obtain ⟨R', d, e⟩ := h π
  obtain ⟨S', d', e'⟩ := h' π
  exact ⟨fun y => R' y ∧ S' y, bounded_locus_and L (bounded_locus_mono d (le_max_left _ _)) (bounded_locus_mono d' (le_max_right _ _)),
    fun x y r => and_congr (e x y r) (e' x y r)⟩

theorem matrix_condition_or (hG : SublatticeShiftAndTailConditions G) (L : FormulaComplexityBounds G) {Γ : AnalyticLocalSection} {R S : ∀ π, Γ.X π → Prop} (h : matrix_abs_value Γ R) (h' : matrix_abs_value Γ S) :
    matrix_abs_value Γ fun π x => R π x ∨ S π x :=
  (matrix_absolute_value_not hG L (matrix_abs_value_and hG L (matrix_absolute_value_not hG L h) (matrix_absolute_value_not hG L h'))).congr fun _ _ => by tauto

theorem matrix_abs_value_imp (hG : SublatticeShiftAndTailConditions G) (L : FormulaComplexityBounds G) {Γ : AnalyticLocalSection} {R S : ∀ π, Γ.X π → Prop} (h : matrix_abs_value Γ R) (h' : matrix_abs_value Γ S) :
    matrix_abs_value Γ fun π x => R π x → S π x :=
  (matrix_condition_or hG L (matrix_absolute_value_not hG L h) h').congr fun _ _ => by tauto

theorem matrix_abs_value_iff (hG : SublatticeShiftAndTailConditions G) (L : FormulaComplexityBounds G) {Γ : AnalyticLocalSection} {R S : ∀ π, Γ.X π → Prop} (h : matrix_abs_value Γ R) (h' : matrix_abs_value Γ S) :
    matrix_abs_value Γ fun π x => R π x ↔ S π x :=
  (matrix_abs_value_and hG L (matrix_abs_value_imp hG L h h') (matrix_abs_value_imp hG L h' h)).congr fun _ _ => by tauto

theorem matrix_abs_value_forall_2 (hG : SublatticeShiftAndTailConditions G) (L : FormulaComplexityBounds G) {Γ : AnalyticLocalSection} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop}
    (blo_104 : subgroup_growth_condition J) (h : matrix_abs_value (Γ.exists_common_coordinate_indexing J) fun p x => R p.1 x p.2) : matrix_abs_value Γ fun π x => ∀ j, R π x j := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', le⟩ := hc.exists_uniform_eventual_bound
  refine ⟨fun π => G (max (c' π) (Nat.card (J π))), hG.comp (hc'.max blo_104.2), fun π => ?_⟩
  have := blo_104.1 π
  choose R' d e using fun j : J π => h ⟨π, j⟩
  exact ⟨fun y => ∀ j, R' j y, L.all _ _ _ _ (le_max_right _ _) fun j =>
    bounded_locus_mono (d j) ((le π j).trans (le_max_left _ _)), fun x y r => forall_congr' fun j => e j x y r⟩

theorem matrix_condition_exists_index (hG : SublatticeShiftAndTailConditions G) (L : FormulaComplexityBounds G) {Γ : AnalyticLocalSection} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop}
    (blo_104 : subgroup_growth_condition J) (h : matrix_abs_value (Γ.exists_common_coordinate_indexing J) fun p x => R p.1 x p.2) : matrix_abs_value Γ fun π x => ∃ j, R π x j :=
  (matrix_absolute_value_not hG L (matrix_abs_value_forall_2 hG L blo_104 (matrix_absolute_value_not hG L h))).congr fun _ _ => not_forall_not.symm

theorem bounded_sigma_fin_index {P : Type} [Pol_100 P] {n : P → ℕ} (hn : SublatticeShiftAndTailConditions n) :
    SublatticeShiftAndTailConditions fun p : (Σ π, Fin (n π + 1)) => p.2.val :=
  (hn.comp (SublatticeShiftAndTailConditions.finsum_sigma_of_finite_support SublatticeShiftAndTailConditions.id')).hei_100 fun p => Nat.lt_succ_iff.mp p.2.isLt

theorem matrix_abs_value_bounded_forall (hG : SublatticeShiftAndTailConditions G) (L : FormulaComplexityBounds G) {Γ : AnalyticLocalSection} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} (hn : SublatticeShiftAndTailConditions n)
    (h : matrix_abs_value (Γ.exists_common_coordinate_indexing fun π => Fin (n π + 1)) fun p x => R p.1 x p.2.val) : matrix_abs_value Γ fun π x => ∀ j ≤ n π, R π x j :=
  (matrix_abs_value_forall_2 hG L (subgroup_growth_condition.fin (hn.add (.const 1))) h).congr fun _ _ =>
    ⟨fun h j => h j.val (Nat.lt_succ_iff.mp j.isLt), fun h j hj => h ⟨j, Nat.lt_succ_of_le hj⟩⟩

theorem matrix_abs_value_bounded_exists (hG : SublatticeShiftAndTailConditions G) (L : FormulaComplexityBounds G) {Γ : AnalyticLocalSection} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} (hn : SublatticeShiftAndTailConditions n)
    (h : matrix_abs_value (Γ.exists_common_coordinate_indexing fun π => Fin (n π + 1)) fun p x => R p.1 x p.2.val) : matrix_abs_value Γ fun π x => ∃ j ≤ n π, R π x j :=
  (matrix_condition_exists_index hG L (R := fun π x (j : Fin (n π + 1)) => R π x j.val) (subgroup_growth_condition.fin (hn.add (.const 1))) h).congr fun _ _ =>
    ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, Nat.lt_succ_of_le hj⟩, h⟩, fun ⟨j, hj⟩ => ⟨j.val, Nat.lt_succ_iff.mp j.isLt, hj⟩⟩

theorem matrix_bound_of_extension (hG : SublatticeShiftAndTailConditions G) (L : FormulaComplexityBounds G) {Γ : AnalyticLocalSection} {Y : ∀ π, Γ.X π → Type 1} {W : Γ.P → Type}
    {r : ∀ π x, Y π x → (W π → ℂ) → Prop} {hh : ∀ π x a, ∃ y, r π x a y} {R : ∀ π x, Y π x → Prop}
    (h1 : matrix_abs_value (Γ.exists_exponential_counting_parameters W) fun π x => ∃ a, r π x.1 a x.2) (h2 : matrix_abs_value (Γ.ext Y W r hh) fun π x => R π x.1 x.2) :
    matrix_abs_value Γ fun π x => ∃ a, R π x a := by
  obtain ⟨c, hc, h1⟩ := h1
  obtain ⟨d, hd, h2⟩ := h2
  refine ⟨fun π => G (G (max (c π) (d π) + 2)), hG.comp (hG.comp ((hc.max hd).add (.const 2))), fun π => ?_⟩
  obtain ⟨maximal_valuation_difference, d1, e1⟩ := h1 π
  obtain ⟨has_prescribed_valuation_weights_1, d2, e2⟩ := h2 π
  refine ⟨fun y => ∃ w, maximal_valuation_difference (Sum.elim y w) ∧ has_prescribed_valuation_weights_1 (Sum.elim y w),
    L.ex _ _ _ _ (bounded_locus_and L (bounded_locus_mono d1 (le_max_left _ _)) (bounded_locus_mono d2 (le_max_right _ _))), fun x y hr => ?_⟩
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨w, hw⟩ := hh π x a
    exact ⟨w, (e1 (x, w) (Sum.elim y w) ⟨hr, rfl⟩).1 ⟨a, hw⟩, (e2 ⟨x, a⟩ (Sum.elim y w) ⟨hr, hw⟩).1 ha⟩
  · rintro ⟨w, hw1, exists_norm_reduction⟩
    obtain ⟨a, ha⟩ := (e1 (x, w) (Sum.elim y w) ⟨hr, rfl⟩).2 hw1
    exact ⟨a, (e2 ⟨x, a⟩ (Sum.elim y w) ⟨hr, ha⟩).2 exists_norm_reduction⟩

theorem matrix_abs_value_of_witness {Γ : AnalyticLocalSection} {Y : ∀ π, Γ.X π → Type 1} {W : Γ.P → Type}
    {r : ∀ π x, Y π x → (W π → ℂ) → Prop} {hh : ∀ π x a, ∃ y, r π x a y} {R : ∀ π x, Y π x → Prop}
    {R' : ∀ π, Γ.X π → (W π → ℂ) → Prop} (h : matrix_abs_value (Γ.exists_exponential_counting_parameters W) fun π x => R' π x.1 x.2)
    (e : ∀ π x a y, r π x a y → (R π x a ↔ R' π x y)) : matrix_abs_value (Γ.ext Y W r hh) fun π x => R π x.1 x.2 := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun π => ?_⟩
  obtain ⟨maximal_valuation_difference, d1, e1⟩ := h π
  exact ⟨maximal_valuation_difference, d1, fun x y hr => (e π x.1 x.2 _ hr.2).trans (e1 (x.1, y ∘ Sum.inr) y ⟨hr.1, rfl⟩)⟩

theorem matrix_abs_value_exists (hG : SublatticeShiftAndTailConditions G) (L : FormulaComplexityBounds G) {Γ : AnalyticLocalSection} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : matrix_abs_value (Γ.exists_exponential_counting_parameters W) fun π x => R π x.1 x.2) : matrix_abs_value Γ fun π x => ∃ a, R π x a := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨fun π => G (c π), hG.comp hc, fun π => ?_⟩
  obtain ⟨R', d, e⟩ := h π
  exact ⟨fun y => ∃ w, R' (Sum.elim y w), L.ex _ _ _ _ d, fun x y r =>
    ⟨fun ⟨a, ha⟩ => ⟨a, (e (x, a) (Sum.elim y a) ⟨r, rfl⟩).1 ha⟩,
      fun ⟨w, hw⟩ => ⟨w, (e (x, w) (Sum.elim y w) ⟨r, rfl⟩).2 hw⟩⟩⟩

theorem matrix_abs_value_forall_family (hG : SublatticeShiftAndTailConditions G) (L : FormulaComplexityBounds G) {Γ : AnalyticLocalSection} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : matrix_abs_value (Γ.exists_exponential_counting_parameters W) fun π x => R π x.1 x.2) : matrix_abs_value Γ fun π x => ∀ a, R π x a :=
  (matrix_absolute_value_not hG L (matrix_abs_value_exists hG L (matrix_absolute_value_not hG L h))).congr fun _ _ => not_exists_not.symm

theorem parameterized_family_snd (L : FormulaComplexityBounds G) {Γ : AnalyticLocalSection} (W : Γ.P → Type) : parameterized_family_condition (Γ.exists_exponential_counting_parameters W) W fun _ x => x.2 :=
  ⟨fun _ => G (primrec_homogeneous_vanishing_bound (X true - X false : MvPolynomial Bool ℤ)), .const _, fun p =>
    ⟨fun y => y (.inr ()) = y (.inl (.inr p.2)), bounded_locus_coordinate_eq L _ _, fun _ _ r =>
      Eq.congr (congrFun r.2 ()) (congrFun r.1.2 p.2)⟩⟩

theorem scalar_family_unit_projection (L : FormulaComplexityBounds G) {Γ : AnalyticLocalSection} : scalar_family_condition (Γ.exists_exponential_counting_parameters fun _ => Unit) fun _ x => x.2 () :=
  (parameterized_family_snd L (Γ := Γ) fun _ => Unit).pullback_of_parameter_condition (.exists_root_reflection_matrix _) fun _ => ()

theorem matrix_condition_exists_scalar (hG : SublatticeShiftAndTailConditions G) (L : FormulaComplexityBounds G) {Γ : AnalyticLocalSection} {R : ∀ π, Γ.X π → ℂ → Prop}
    (h : matrix_abs_value (Γ.exists_exponential_counting_parameters fun _ => Unit) fun π x => R π x.1 (x.2 ())) : matrix_abs_value Γ fun π x => ∃ a, R π x a :=
  (matrix_abs_value_exists hG L h).congr fun _ _ => ⟨fun ⟨a, ha⟩ => ⟨fun _ => a, ha⟩, fun ⟨a, ha⟩ => ⟨a (), ha⟩⟩

theorem matrix_abs_value_forall_1 (hG : SublatticeShiftAndTailConditions G) (L : FormulaComplexityBounds G) {Γ : AnalyticLocalSection} {R : ∀ π, Γ.X π → ℂ → Prop}
    (h : matrix_abs_value (Γ.exists_exponential_counting_parameters fun _ => Unit) fun π x => R π x.1 (x.2 ())) : matrix_abs_value Γ fun π x => ∀ a, R π x a :=
  (matrix_absolute_value_not hG L (matrix_condition_exists_scalar hG L (matrix_absolute_value_not hG L h))).congr fun _ _ => not_exists_not.symm

theorem polynomial_zero_locus_definable (hG : SublatticeShiftAndTailConditions G) (L : FormulaComplexityBounds G) {Γ : AnalyticLocalSection} {W : Γ.P → Type} (p : ∀ π, MvPolynomial (W π) ℤ)
    (hp : SublatticeShiftAndTailConditions fun π => primrec_homogeneous_vanishing_bound (p π)) : matrix_abs_value (Γ.exists_exponential_counting_parameters W) fun π x => aeval x.2 (p π) = 0 :=
  ⟨fun π => G (primrec_homogeneous_vanishing_bound (p π)), hG.comp hp, fun π =>
    ⟨_, (L.zero (W π) (p π) _ le_rfl).exists_polynomial_lift_with_support Sum.inr, fun _ _ r =>
      Iff.of_eq (congrArg (fun z => aeval z (p π) = 0) r.2)⟩⟩

end w_arith.EffectiveForm_1.PolynomialCoordinates_2
