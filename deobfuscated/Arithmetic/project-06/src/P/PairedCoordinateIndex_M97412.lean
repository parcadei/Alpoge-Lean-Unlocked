module
public import P.ArithmeticSchemeCondition_M82565
public import P.NumberFieldExtensionCondition_M22139
public import P.PoleBoundData_M68380

@[expose] public section

namespace w_arith.V.SchemeSetting_1
def field_degree_bound_9 : ℕ → ℕ := EffectiveForm_1.jump_1 NumberFieldProjectiveHeights.height_growth_bound
def field_height_bound : ℕ → ℕ := EffectiveForm_1.jump_1 NumberFieldProjectiveHeights.weierstrass_scale
end w_arith.V.SchemeSetting_1

noncomputable section
namespace w_arith.V.SchemeSetting_1
open AlgebraicGeometry NumberField Module MvPolynomial w_arith.V.EffectiveForm_1 ProperIntegralSchemeData

section Defs
variable {k : Type} [Field k] [NumberField k] {V : ProperIntegralSchemeData k} {D : V.X.IdealSheafData}

def ideal_sheaf_tuple_condition (D : V.X.IdealSheafData) {t : ℕ} (u : Fin t → V.K) : Prop :=
  ∀ x : V.X, ∃ (y : Fin V.dim → V.X.presheaf.stalk x) (J : Finset (Fin V.dim)) (U : V.X.affineOpens) (hx : x ∈ U.1)
    (h : Γ(V.X, U.1)), (∀ a : V.X.presheaf.stalk x, ∃ c : Fin V.dim → V.X.presheaf.stalk x,
      KaehlerDifferential.D k V.K (algebraMap _ V.K a) =
        ∑ i, algebraMap _ V.K (c i) • KaehlerDifferential.D k V.K (algebraMap _ V.K (y i))) ∧
      D.ideal U = Ideal.span {h} ∧ Associated (V.X.presheaf.germ U.1 x hx h) (∏ i ∈ J, y i) ∧
      ∀ i ∈ J, algebraMap _ V.K (y i) ∈ Set.range u

def paired_coordinate_index {M : ℕ} (i : Fin (M + 1)) : Fin (2 * M + 1 + 1) := ⟨2 * i, by omega⟩

def differential_form_condition_2 (g : ℕ) (d : V.PrimitiveElementDerivationData D) (T : Fin V.dim → Fin (V.M + 1)) {N : ℕ}
    (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  height_index_condition g d.unit_torsion_decomposition (fun l => paired_coordinate_index (T l)) ∧ N ≤ g ∧
    (∃ t ≤ g, ∃ u : Fin t → V.K, (∀ l, Quo_100 g (V.exists_homogeneous_tensor_poly d.θ) (u l)) ∧ ideal_sheaf_tuple_condition D u) ∧
    ∀ i, ∃ f : V.K, Quo_100 g (V.exists_homogeneous_tensor_poly d.θ) f ∧ ω i = f • exteriorPower.ιMulti V.K V.dim
      fun l => KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)
end Defs

def degree_error_condition_1 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : ProperIntegralSchemeData k) (D : V.X.IdealSheafData)
    (d : V.PrimitiveElementDerivationData D) (T : Fin V.dim → Fin (V.M + 1)) (a N : ℕ) (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    (∀ i, V.differential_divisor_condition D a (ω i)) → a ≤ g → differential_form_condition_2 g d T ω →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F), P.pt ∉ D.support →
      ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), point_relation P V.coord y → point_relation P ω z → y 0 ≠ 0 →
        (Exceptional_1 (e g (finrank k F)) fun l => y (T l) / y 0) ∨
          Height.logHeight z / finrank k F ≤ V.ideal_sheaf_height D y +
            (a + 1 / (g + 1) : ℝ) * (Height.logHeight y / finrank k F) +
            err g (finrank k F) (Real.log |(discr F : ℝ)|) (Real.log |(discr k : ℝ)|)

variable (G : ℕ → ℕ)

def shifted_degree_error_condition : Prop := degree_error_condition_1 (faltings_coset_bound G) fun g r L L₀ => L / r - L₀ + G (g + r)
def number_field_extension_condition_105 : Prop := degree_error_condition_1 (fun g _ => G g) fun g r L _ => G (g + r) * (1 + L)

def exceptional_generator_arithmetic_bounds : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : 𝓞 k), θ ≠ 0 →
  IntermediateField.adjoin ℚ {(θ : k)} = ⊤ → (Exceptional_1 g fun _ : Unit => (θ : k)) →
    finrank ℚ k ≤ g ∧ |discr k| ≤ G g ∧ Height.logHeight₁ (θ : k) ≤ G g ∧
      ∃ R : ℕ, 0 < R ∧ R ≤ G g ∧ θ ∣ R ∧ ∀ c : 𝓞 k, R * c ∈ Algebra.adjoin ℤ {θ}
def intermediate_field_height_bound_4 : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : ProperIntegralSchemeData k)
  (D : V.X.IdealSheafData) (d : V.PrimitiveElementDerivationData D), (Exceptional_1 g fun _ : Unit => (d.θ : k)) →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (y : Fin (V.M + 1) → F),
      (∃ (H : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), H.IsHomogeneous e ∧
        V.mem_witt_ideal_saturation D H ∧ aeval y (H.map (algebraMap (𝓞 k) k)) ≠ 0) → y ≠ 0 →
      (finrank ℚ k : ℝ) * d.unit_torsion_decomposition.projective_height_1 (integral_parameter_coordinate V.M d.θ y) ≤ V.ideal_sheaf_height D y + G g ∧
        Height.logHeight (integral_parameter_coordinate V.M d.θ y) ≤ Height.logHeight y + G g * finrank k F
def intermediate_field_bound_condition : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : ProperIntegralSchemeData k)
  (D : V.X.IdealSheafData) (d : V.PrimitiveElementDerivationData D) (T : Fin V.dim → Fin (V.M + 1)) (a N : ℕ)
  (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]) (E : ⋀[V.K]^V.dim Ω[V.K⁄k] →ₗ[V.K] V.K), derivation_basis_compatibility d.aev_100 E →
    (∀ i, V.differential_divisor_condition D a (ω i)) → differential_form_condition_2 g d T ω →
      NumberFieldProjectiveHeights.MatrixNormConvexity (g + 2 * (g + 1) ^ 2) d.unit_torsion_decomposition 1 a fun i => E (ω i)
def arithmetic_extension_condition_1 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralSchemeData k)
  (D : V.X.IdealSheafData), ideal_sheaf_condition_2 D → ∀ (N : ℕ) (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    ∃ (g : ℕ) (d : V.PrimitiveElementDerivationData D) (T : Fin V.dim → Fin (V.M + 1)), differential_form_condition_2 g d T ω

def field_extension_height_condition : Prop := ∀ G G', Lift G G' → exceptional_generator_arithmetic_bounds G'
def intermediate_field_height_bound_of_lift : Prop := ∀ G G', Lift G G' → exceptional_generator_arithmetic_bounds G → intermediate_field_height_bound_4 G'
def intermediate_field_condition_26 : Prop := chart_fiber_iff_formal_series_relation → intermediate_field_arithmetic_condition → intermediate_field_bound_condition
def number_field_extension_condition_9 : Prop := number_field_extension_condition_11 → exists_residue_evaluation_alg_hom → exists_integral_homogeneous_separator → intermediate_field_bound_condition →
  ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → exceptional_generator_arithmetic_bounds G → intermediate_field_height_bound_4 G →
    (NumberFieldProjectiveHeights.degree_height_condition_1 G → shifted_degree_error_condition G') ∧ (NumberFieldProjectiveHeights.height_comparison_principle G → number_field_extension_condition_105 G')
def number_field_extension_bound : Prop := exists_model_of_normal_crossings → number_field_intersection_condition_1 → chart_localization_iff_formal_series_relation → exists_closed_specialization_in_open →
  local_coordinates_span_differentials → arithmetic_extension_condition_1
def intermediate_field_height_condition_7 : Prop := arithmetic_extension_condition_1 → ∀ G, shifted_degree_error_condition G → arithmetic_scheme_condition

def number_field_extension_condition_7 : Prop := (Computable field_degree_bound_9 ∧ shifted_degree_error_condition field_degree_bound_9) ∧
  Computable field_height_bound ∧ number_field_extension_condition_105 field_height_bound

end w_arith.V.SchemeSetting_1
