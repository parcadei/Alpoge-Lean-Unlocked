import P.PolynomialZeroLocusDefinable_M57437
noncomputable section
namespace w_arith.EffectiveForm_1.PolynomialCoordinates_2
open w_arith.EffectiveForm_1 MvPolynomial SearchHeights_1 Encodable
open scoped Classical

variable {G : ℕ → ℕ}

theorem parameterized_family_transfer (hG : SublatticeShiftAndTailConditions G) (L : FormulaComplexityBounds G) (SL : SearchEncodingBounds) {Γ : AnalyticLocalSection} {W : Γ.P → Type}
    {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} {a : ∀ π, Γ.X π → W π → ℂ}
    (h : matrix_abs_value (Γ.exists_exponential_counting_parameters W) fun π x => R π x.1 x.2) (ha : parameterized_family_condition Γ W a) : matrix_abs_value Γ fun π x => R π x (a π x) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨d, hd, ha⟩ := ha
  obtain ⟨d', hd', le⟩ := hd.exists_uniform_eventual_bound
  have hb : SublatticeShiftAndTailConditions fun π => max (max (G 0) (d' π)) (c π) := ((SublatticeShiftAndTailConditions.const _).max hd').max hc
  refine ⟨fun π => G (G (max (G (max (max (G 0) (d' π)) (c π))) (c π) + 2)),
    hG.comp (hG.comp (((hG.comp hb).max hc).add (.const 2))), fun π => ?_⟩
  obtain ⟨maximal_valuation_difference, ⟨E, v, hE, hR1⟩, e1⟩ := h π
  choose T polynomial_bound_transform eT using fun j : W π => ha ⟨π, j⟩
  have hQ : bounded_locus_condition (G (max (max (G 0) (d' π)) (c π))) fun y : Γ.V π ⊕ Fin (c π) → ℂ => ∀ i, indexed_coordinate_constraint v T i y :=
    L.all _ _ _ _ (by simp) fun i => bounded_coordinate_locus_1 L (fun j => bounded_locus_mono (polynomial_bound_transform j)
      (le_max_of_le_left (le_max_of_le_right (le π j)))) (le_max_of_le_left (le_max_left _ _)) i
  have hS : bounded_locus_condition (c π) fun y : Γ.V π ⊕ Fin (c π) → ℂ => siegel_scale_estimate E fun i => (mat_100 (c π) v i).elim 0 y :=
    ⟨E, mat_100 (c π) v, hE, fun _ => Iff.rfl⟩
  refine ⟨fun y => ∃ u : Fin (c π) → ℂ, (∀ i, indexed_coordinate_constraint v T i (Sum.elim y u)) ∧
      siegel_scale_estimate E fun i => (mat_100 (c π) v i).elim 0 (Sum.elim y u),
    L.ex _ _ _ _ (bounded_locus_and L (bounded_locus_mono hQ (le_max_left _ _)) (bounded_locus_mono hS (le_max_right _ _))), fun x y hr => ?_⟩
  have key : ∀ (j : W π) (t : ℂ), T j (Sum.elim y fun _ => t) ↔ t = a π x j := fun j t =>
    (eT j (x, fun _ => t) (Sum.elim y fun _ => t) ⟨hr, rfl⟩).symm
  refine (e1 (x, a π x) (Sum.elim y (a π x)) ⟨hr, rfl⟩).trans ((hR1 _).trans ?_)
  constructor
  · intro hs
    refine ⟨fun i => (v i).elim 0 (Sum.elim (fun _ => 0) (a π x)), fun i => coordinate_condition_of_sum_elim fun j wed_100 =>
      (key j _).2 (by simp [wed_100]), SL.mab_100 E _ _ (fun i hi =>
        (coordinate_elim_eq (lt_of_lt_of_le hi hE) fun j wed_100 => by simp [wed_100]).symm) hs⟩
  · rintro ⟨u, hw, hs⟩
    refine SL.mab_100 E _ _ (fun i hi => coordinate_elim_eq (lt_of_lt_of_le hi hE) fun j wed_100 => ?_) hs
    exact (key j _).1 ((coordinate_test_inr_iff (i := ⟨i, lt_of_lt_of_le hi hE⟩) wed_100).1 (hw _))

theorem relation_of_same_power_classes (iterated_bound_of_le : PowerClassTransfer) {P : Type} [Pol_100 P] {V : P → Type} {R : ∀ π, (V π → ℂ) → Prop} (h : uniform_complex_relation V R)
    (π : P) (y y' : V π → ℂ) (hs : SamePowerClasses y y') (hy : R π y) : R π y' := by
  obtain ⟨c, -, h⟩ := h
  obtain ⟨R', ⟨E, v, -, hR'⟩, e⟩ := h π
  have key : ∀ z : V π → ℂ, R π z ↔ siegel_scale_estimate E fun i => (v i).elim 0 (Sum.elim Empty.elim z) := fun z =>
    (e (PUnit.unit, z) (Sum.elim Empty.elim z) ⟨trivial, rfl⟩).trans (hR' _)
  have hf : ∀ z : V π → ℂ, (fun i => (v i).elim 0 (Sum.elim Empty.elim z)) =
      fun i => aeval z ((v i).elim 0 (Sum.elim Empty.elim X : Empty ⊕ V π → MvPolynomial (V π) ℤ)) := by
    intro z
    funext i
    cases v i with
    | none => simp
    | some s =>
      cases s with
      | inl k => exact k.elim
      | inr k => simp
  refine (key y').2 (iterated_bound_of_le.shadow E _ _ (fun p => ?_) ((key y).1 hy))
  rw [hf y, hf y', ← aeval_bind₁, ← aeval_bind₁]
  exact hs _

abbrev restrict_analytic_section {Γ : AnalyticLocalSection} (R : ∀ π, Γ.X π → Prop) : AnalyticLocalSection :=
  Γ.ext (fun π x => ULift.{1} (PLift (R π x))) (fun _ => Empty) (fun _ _ _ _ => True)
    fun _ _ _ => ⟨fun e => e.elim, trivial⟩

theorem matrix_bound_exists_1 (hG : SublatticeShiftAndTailConditions G) (L : FormulaComplexityBounds G) {Γ : AnalyticLocalSection} {R : ∀ π, Γ.X π → Prop} (hR : matrix_abs_value Γ R)
    {S : ∀ π x, R π x → Prop} (h : matrix_abs_value (restrict_analytic_section R) fun π x => S π x.1 x.2.down.down) :
    matrix_abs_value Γ fun π x => ∃ h, S π x h :=
  (matrix_bound_of_extension hG L (R := fun π x a => S π x a.down.down) ((hR.pull (.family_projection Γ _)).congr fun _ _ =>
      ⟨fun ⟨a, _⟩ => a.down.down, fun h => ⟨⟨⟨h⟩⟩, trivial⟩⟩) h).congr fun _ _ =>
    ⟨fun ⟨h, hs⟩ => ⟨⟨⟨h⟩⟩, hs⟩, fun ⟨a, hs⟩ => ⟨a.down.down, hs⟩⟩

theorem section_relation_pullback (hG : SublatticeShiftAndTailConditions G) (L : FormulaComplexityBounds G) {Γ : AnalyticLocalSection} {R : ∀ π, Γ.X π → Prop} {S : ∀ π x, R π x → Prop}
    (hR : matrix_abs_value Γ R) (h : ∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) (h : ∀ π (x : Γ'.X π), R (ρ.par π) (ρ.pt x)),
      matrix_abs_value Γ' fun π x => S (ρ.par π) (ρ.pt x) (h π x)) : matrix_abs_value Γ fun π x => ∃ h, S π x h :=
  matrix_bound_exists_1 hG L hR (h _ (.extension_to_section _ _ _ _ _) fun _ x => x.2.down.down)

theorem section_relation_descent (hG : SublatticeShiftAndTailConditions G) (L : FormulaComplexityBounds G) {Γ : AnalyticLocalSection} {R S : ∀ π, Γ.X π → Prop} (hR : matrix_abs_value Γ R)
    (h : ∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ), (∀ π (x : Γ'.X π), R (ρ.par π) (ρ.pt x)) →
      matrix_abs_value Γ' fun π x => S (ρ.par π) (ρ.pt x)) : matrix_abs_value Γ fun π x => R π x ∧ S π x :=
  (matrix_bound_exists_1 hG L (S := fun π x _ => S π x) hR (h _ (.extension_to_section _ _ _ _ _) fun _ x => x.2.down.down)).congr
    fun _ _ => ⟨fun ⟨h, hs⟩ => ⟨h, hs⟩, fun ⟨h, hs⟩ => ⟨h, hs⟩⟩

end w_arith.EffectiveForm_1.PolynomialCoordinates_2
