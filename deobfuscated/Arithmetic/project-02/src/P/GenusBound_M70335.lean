module
public import P.ExplicitInequalities_M91314
public import P.Tower_M26075

@[expose] public section

noncomputable section
namespace w_arith.LogarithmicHeights_1
open AbcStatement_1 NumberField MvPolynomial Module w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.NumberFieldProjectiveHeights w_arith.polynomial_submodule_integrality_condition

def genus_bound_2 (g : ℕ) : ℕ := tower_1 8 (10 ^ 25 * (g + 1) ^ 2)

def genus_degree_bound_3 (g : ℕ) : ℕ := tower_1 8 (10 ^ 27 * (g + 1) ^ 4)

def logarithmic_degree_bound (B d : ℕ) (L : ℝ) : ℝ := B * (L / d + (1 + Real.log d) ^ B)

def exceptional_or_normalized_height_le_error (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : HomogeneousPrimeIdeal k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (f : Fin (n + 1) → V.coordinate_field_of_two_families),
    let w := derivation_minor_term V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, Alg_102 g t (w o)) →
      (∀ i, Quo_100 g w (f i)) → BigDivisorial_1 k m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.DifferentialGenericPoint x → x b ≠ 0 →
        (Exceptional_1 (e g (finrank ℚ F)) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤ err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def logarithmic_bound_condition_3 : Prop := height_bound_with_error (fun g _ => genus_bound_2 g) fun g _ d L => logarithmic_degree_bound (genus_bound_2 g) d L
def genus_log_degree_height_error : Prop := uniform_height_error_bound (fun _ P m f => ∀ i, height_pair_condition P m 0 (f i)) genus_bound_2
  (fun g _ => genus_bound_2 g) fun g d L => logarithmic_degree_bound (genus_bound_2 g) d L
def uniform_error_with_log_degree_bound : Prop :=
  exceptional_or_normalized_height_le_error (fun g _ => genus_degree_bound_3 g) fun g d L => logarithmic_degree_bound (genus_degree_bound_3 g) d L
def genus_degree_height_condition : Prop := polynomial_submodule_integrality_condition.degree_height_condition_1 genus_bound_2
def number_field_tower_condition_1 : Prop := polynomial_submodule_integrality_condition.bombieri_lang_height_condition_1 genus_bound_2
def intermediate_field_condition_3 : Prop :=
  exceptional_or_normalized_height_le_error (faltings_coset_bound genus_degree_bound_3) fun g d L => genus_degree_bound_3 g * (L / d) + genus_degree_bound_3 (g + d)

end w_arith.LogarithmicHeights_1
