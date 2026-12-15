module
public import P.BombieriLangConjecture_M17540
public import P.PoleBoundData_M68380

@[expose] public section

namespace w_arith.V.SchemeSetting_1
def degree_growth : ℕ → ℕ := EffectiveForm_1.jump_1 NumberFieldProjectiveHeights.weierstrass_scale
end w_arith.V.SchemeSetting_1

noncomputable section
namespace w_arith.V.SchemeSetting_1
open NumberField Module MvPolynomial w_arith.V.EffectiveForm_1

def derivation_minor_term {k : Type} [Field k] (V : HomogeneousPrimeIdeal k) (θ : k) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    Option (Fin (V.M + 1)) → V.coordinate_field_of_two_families := fun o => o.elim (algebraMap k _ θ) fun i =>
  ⟨V.exists_geometric_bound_of_generators i / V.exists_geometric_bound_of_generators b, IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩

def projective_image_condition_1 {k K : Type} [Field k] [Field K] [Algebra k K] (Y : ProjectiveImageCriterion k K) (m : ℕ) {n : ℕ} (t : Fin n → K)
    (f : Fin (n + 1) → K) : Prop :=
  let ω : Fin (n + 1) → PluriForm_1 k K n m := fun i =>
    f i • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD_1 k n t : PluriForm_1 k K n m)
  IndependentRatios_1 k n m ω ∧ ∀ i c (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber c)), IsRegularOn_1 k n m (Y.localRing_1 c q) (ω i)

def effective_bombieri_lang (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : HomogeneousPrimeIdeal k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (Y : ProjectiveImageCriterion k V.coordinate_field_of_two_families) (f : Fin (n + 1) → V.coordinate_field_of_two_families),
    let w := derivation_minor_term V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + Y.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, Alg_102 g t (w o)) →
      (∀ j, Quo_100 g w (Y.x j)) → (∀ i, Quo_100 g w (f i)) → projective_image_condition_1 Y m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.DifferentialGenericPoint x → x b ≠ 0 →
        (Exceptional_1 (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def bombieri_lang_conjecture_4 : Prop := bombieri_lang_conjecture_17 → bombieri_lang_condition_4 → bombieri_lang_conjecture_15 → regular_differential_of_det_expansions →
  ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → Field.log_height_bound_of_nonvanishing G → quot_of_size_height_bound G → NumberFieldProjectiveHeights.bombieri_lang_growth G →
    effective_bombieri_lang G'
def uniform_bombieri_lang_conjecture : Prop := ∀ G, effective_bombieri_lang G → bombieri_lang_conjecture_8

def bombieri_lang_uniformity_1 : Prop := Computable degree_growth ∧ effective_bombieri_lang degree_growth

end w_arith.V.SchemeSetting_1
