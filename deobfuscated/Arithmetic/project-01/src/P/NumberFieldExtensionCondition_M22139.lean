module
public import P.ExistsHomogeneousTensorPoly_M60675

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry NumberField Module MvPolynomial ProperIntegralSchemeData

def exists_nonzero_integral_primitive_element : Prop :=
  ∀ (k : Type) [Field k] [NumberField k],
    ∃ θ : 𝓞 k, θ ≠ 0 ∧ IntermediateField.adjoin ℚ {(θ : k)} = ⊤

def homogeneous_tensor_coordinates_generate_field : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralSchemeData k) (θ : 𝓞 k), θ ≠ 0 →
    IntermediateField.adjoin ℚ {(θ : k)} = ⊤ →
    IntermediateField.adjoin ℚ (Set.range (V.exists_homogeneous_tensor_poly θ)) = ⊤

def number_field_intersection_condition_1 : Prop :=
  ∀ (k : Type) [Field k] (V : ProperIntegralSchemeData k), Module.rank V.K Ω[V.K⁄k] = V.dim

def derivation_basis_of_differential_rank : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K] (n : ℕ),
    Module.rank K Ω[K⁄k] = n → Nonempty (Basis (Fin n) K (Derivation ℚ K K))

def number_field_extension_condition_11 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K] (n : ℕ),
    Module.rank K Ω[K⁄k] = n → ∀ aev_100 : Basis (Fin n) K (Derivation ℚ K K),
    ∃ E : ⋀[K]^n Ω[K⁄k] →ₗ[K] K, derivation_basis_compatibility aev_100 E ∧ Function.Injective E

def tensor_ratio_adjoin_eq_coordinate_ratio_adjoin : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralSchemeData k) (θ : 𝓞 k), θ ≠ 0 →
    IntermediateField.adjoin ℚ {(θ : k)} = ⊤ → ∀ j : Fin (2 * V.M + 1 + 1),
    ((Algebra.adjoin ℚ (Set.range fun i => V.exists_homogeneous_tensor_poly θ i / V.exists_homogeneous_tensor_poly θ j) : Subalgebra ℚ V.K) :
        Set V.K) =
      Algebra.adjoin k (Set.range fun i => V.coord i / V.coord ⟨j / 2, by have := j.isLt; omega⟩)

def chart_localization_iff_formal_series_relation : Prop :=
  ∀ (k : Type) [Field k] (V : ProperIntegralSchemeData k) (b : Fin (V.M + 1))
    (q : PrimeSpectrum (Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b))),
    ∃ x ∈ (V.exists_chart_for_parameter_fiber b).1, ∀ y : V.K,
      (∃ s : Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b), s ∉ q.asIdeal ∧
        (s : V.K) * y ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b)) ↔
      formal_series_relation x y

def chart_fiber_iff_formal_series_relation : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralSchemeData k)
    (D : V.X.IdealSheafData) (d : V.PrimitiveElementDerivationData D) (j : Fin (2 * V.M + 1 + 1))
    (q : PrimeSpectrum (d.unit_torsion_decomposition.exists_chart_for_parameter_fiber j)),
    ∃ x ∈ (V.exists_chart_for_parameter_fiber ⟨j / 2, by have := j.isLt; omega⟩).1, ∀ y : V.K,
      d.unit_torsion_decomposition.chart_fiber_condition j q y ↔ formal_series_relation x y

def number_field_extension_condition_68 : Prop := tensor_ratio_adjoin_eq_coordinate_ratio_adjoin → chart_localization_iff_formal_series_relation → chart_fiber_iff_formal_series_relation

def exists_closed_specialization_in_open : Prop :=
  ∀ (k : Type) [Field k] (V : ProperIntegralSchemeData k) (x : V.X) (U : V.X.Opens), x ∈ U →
    ∃ x' ∈ U, x ⤳ x' ∧ IsClosed ({x'} : Set V.X)

def independent_differentials_spanning_condition : Prop :=
  ∀ (k : Type) [Field k] (V : ProperIntegralSchemeData k) (x : V.X),
    ∃ b : Fin V.dim → V.X.presheaf.stalk x,
      (∀ a : V.X.presheaf.stalk x, ∃ c : Fin V.dim → V.X.presheaf.stalk x,
        KaehlerDifferential.D k V.K (algebraMap _ V.K a) =
          ∑ i, algebraMap _ V.K (c i) • KaehlerDifferential.D k V.K (algebraMap _ V.K (b i))) ∧
      LinearIndependent V.K fun i => KaehlerDifferential.D k V.K (algebraMap _ V.K (b i))

def local_coordinates_span_differentials : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralSchemeData k) (x : V.X),
    IsClosed ({x} : Set V.X) → ∀ (c : ℕ) (y : Fin c → V.X.presheaf.stalk x),
    local_coordinate_condition (V.X.presheaf.stalk x) c y →
    ∃ h : c = V.dim, ∀ a : V.X.presheaf.stalk x, ∃ e : Fin V.dim → V.X.presheaf.stalk x,
      KaehlerDifferential.D k V.K (algebraMap _ V.K a) =
        ∑ i, algebraMap _ V.K (e i) •
          KaehlerDifferential.D k V.K (algebraMap _ V.K (y (Fin.cast h.symm i)))

def intermediate_field_arithmetic_condition : Prop :=
  ∀ (k K O : Type) [Field k] [Field K] [Algebra k K] [CommRing O] [Algebra O K] (n : ℕ)
    (y : Fin n → O), (∀ a : O, ∃ c : Fin n → O,
      KaehlerDifferential.D k K (algebraMap O K a) =
        ∑ i, algebraMap O K (c i) • KaehlerDifferential.D k K (algebraMap O K (y i))) →
    ∀ (T : ℕ) (c : Fin T → O) (a : Fin T → Fin n → O), ∃ s : O,
      ∑ τ, algebraMap O K (c τ) • exteriorPower.ιMulti K n
          (fun i => KaehlerDifferential.D k K (algebraMap O K (a τ i))) =
        algebraMap O K s • exteriorPower.ιMulti K n
          (fun i => KaehlerDifferential.D k K (algebraMap O K (y i)))

def regular_form_local_wedge_representation : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralSchemeData k) (x : V.X),
    IsClosed ({x} : Set V.X) → ∀ (c : ℕ) (y : Fin c → V.X.presheaf.stalk x),
    local_coordinate_condition (V.X.presheaf.stalk x) c y →
    ∃ h : c = V.dim, ∀ ω, V.top_form_regular_at x ω → ∃ s : V.X.presheaf.stalk x,
      ω = algebraMap _ V.K s • exteriorPower.ιMulti V.K V.dim
        (fun i => KaehlerDifferential.D k V.K (algebraMap _ V.K (y (Fin.cast h.symm i))))

def number_field_descent_condition_6 : Prop :=
  independent_differentials_spanning_condition → local_coordinates_span_differentials → intermediate_field_arithmetic_condition → regular_form_local_wedge_representation

def number_field_compositum_condition_1 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralSchemeData k)
    (D : V.X.IdealSheafData), ideal_sheaf_condition_2 D → ∀ (a : ℕ) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]),
    V.differential_divisor_condition D a ω → ∀ (x : V.X) (b : Fin (V.M + 1)),
    IsClosed ({x} : Set V.X) → x ∈ (V.exists_chart_for_parameter_fiber b).1 →
    ∃ (T : ℕ) (c : Fin T → V.K) (u : Fin T → Fin V.dim → V.K),
      (∀ τ, formal_series_relation x (c τ)) ∧ (∀ τ i, V.local_ideal_sheaf_membership D x (u τ i)) ∧
      (V.coord 0 / V.coord b) ^ a • ω = ∑ τ, c τ • exteriorPower.ιMulti V.K V.dim
        (fun i => (u τ i)⁻¹ • KaehlerDifferential.D k V.K (u τ i))

def number_field_embedding_condition_5 : Prop := regular_form_local_wedge_representation → number_field_compositum_condition_1

def regular_differential_of_divisor_condition : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralSchemeData k)
    (D : V.X.IdealSheafData), ideal_sheaf_condition_2 D → ∀ (d : V.PrimitiveElementDerivationData D)
    (E : ⋀[V.K]^V.dim Ω[V.K⁄k] →ₗ[V.K] V.K), derivation_basis_compatibility d.aev_100 E →
    ∀ (a : ℕ) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]), V.differential_divisor_condition D a ω →
    d.unit_torsion_decomposition.is_regular_differential 1 a (E ω)

def intermediate_field_degree_condition_5 : Prop :=
  chart_fiber_iff_formal_series_relation → exists_closed_specialization_in_open → number_field_compositum_condition_1 → regular_differential_of_divisor_condition

def exists_stalk_unit_off_support : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralSchemeData k)
    (D : V.X.IdealSheafData) (x : V.X), x ∉ D.support →
    ∃ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), G.IsHomogeneous e ∧ V.mem_witt_ideal_saturation D G ∧
      ∀ b, x ∈ (V.exists_chart_for_parameter_fiber b).1 → ∃ c : V.X.presheaf.stalk x, IsUnit c ∧
        algebraMap _ V.K c = aeval (fun i => V.coord i / V.coord b) (G.map (algebraMap (𝓞 k) k))

def integral_parameter_evaluation_identity : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralSchemeData k)
    (D : V.X.IdealSheafData) (θ : 𝓞 k), θ ≠ 0 → IntermediateField.adjoin ℚ {(θ : k)} = ⊤ →
    ∃ (N L : ℕ), 0 < N ∧ ∀ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ),
      G.IsHomogeneous e → V.mem_witt_ideal_saturation D G → ∀ b : Fin (V.M + 1),
      ∃ g : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ, g.IsHomogeneous (e + L) ∧
        V.ideal_sheaf_polynomial_condition θ D g ∧ ∀ (F : Type) [Field F] [Algebra k F] (y : Fin (V.M + 1) → F),
          aeval (integral_parameter_coordinate V.M θ y) g = N * y b ^ L * aeval y (G.map (algebraMap (𝓞 k) k))

def homogeneous_ideal_sheaf_generators : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralSchemeData k)
    (D : V.X.IdealSheafData) (θ : 𝓞 k),
    ∃ (r : ℕ) (g : Fin r → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ) (deg : Fin r → ℕ),
      (∀ j, (g j).IsHomogeneous (deg j)) ∧ (∀ j, V.ideal_sheaf_polynomial_condition θ D (g j)) ∧
      ∀ G e, G.IsHomogeneous e → V.ideal_sheaf_polynomial_condition θ D G → G ∈ Ideal.span (Set.range g)

def exists_model_of_normal_crossings : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralSchemeData k)
    (D : V.X.IdealSheafData), ideal_sheaf_condition_2 D → Nonempty (V.PrimitiveElementDerivationData D)

def number_field_specialization_condition_14 : Prop :=
  exists_nonzero_integral_primitive_element → homogeneous_tensor_coordinates_generate_field → number_field_intersection_condition_1 → derivation_basis_of_differential_rank →
    exists_stalk_unit_off_support → integral_parameter_evaluation_identity → homogeneous_ideal_sheaf_generators → exists_model_of_normal_crossings

def number_field_height_condition_36 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralSchemeData k)
    (D : V.X.IdealSheafData) (d : V.PrimitiveElementDerivationData D), ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (y : Fin (V.M + 1) → F),
      (∃ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), G.IsHomogeneous e ∧
        V.mem_witt_ideal_saturation D G ∧ aeval y (G.map (algebraMap (𝓞 k) k)) ≠ 0) →
      (finrank ℚ k : ℝ) * d.unit_torsion_decomposition.projective_height_1 (integral_parameter_coordinate V.M d.θ y) ≤
        V.ideal_sheaf_height D y + C

def number_field_extension_condition_34 : Prop := integral_parameter_evaluation_identity → number_field_height_condition_36

def exists_integral_homogeneous_separator : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralSchemeData k)
    (D : V.X.IdealSheafData) (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F)
    (y : Fin (V.M + 1) → F), P.pt ∉ D.support → point_relation P V.coord y →
    ∃ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), G.IsHomogeneous e ∧ V.mem_witt_ideal_saturation D G ∧
      aeval y (G.map (algebraMap (𝓞 k) k)) ≠ 0

def intermediate_field_generation_condition_3 : Prop := exists_stalk_unit_off_support → exists_integral_homogeneous_separator

def number_field_conjugacy_condition : Prop :=
  ∃ V : ProperIntegralSchemeData ℚ, V.dim = 1 ∧ Nonempty (V.FieldValuedPoint ℚ) ∧
    ∃ ω, ω ≠ 0 ∧ V.differential_divisor_condition ⊤ 2 ω

def integral_parameter_log_height_le : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (θ : 𝓞 k), θ ≠ 0 → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (M : ℕ) (y : Fin (M + 1) → F), y ≠ 0 →
      Height.logHeight (integral_parameter_coordinate M θ y) ≤ Height.logHeight y + C * finrank k F

def number_field_intersection_condition : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralSchemeData k) (A : Subalgebra ℚ V.K),
    A.FG → ∃ Z : TopologicalSpace.Closeds V.X, Z ≠ ⊤ ∧ ∀ x : V.X, x ∉ Z → ∀ a ∈ A, formal_series_relation x a

def exists_residue_evaluation_alg_hom : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralSchemeData k) (A : Subalgebra ℚ V.K)
    (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F),
    (∀ a ∈ A, formal_series_relation P.pt a) → ∃ φ : A →ₐ[ℚ] F, ∀ (a : A) (c : V.X.presheaf.stalk P.pt),
      algebraMap _ V.K c = (a : V.K) → φ a = P.iso ((V.X.residue P.pt).hom c)

def number_field_lifting_condition : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralSchemeData k)
    (D : V.X.IdealSheafData), ideal_sheaf_condition_2 D → ∀ (d : V.PrimitiveElementDerivationData D) (a N : ℕ)
    (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]), (∀ i, V.differential_divisor_condition D a (ω i)) →
    ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ (Z : TopologicalSpace.Closeds V.X) (C : ℝ), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r →
    ∀ P : V.FieldValuedPoint F, P.pt ∉ Z →
    ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), point_relation P V.coord y → point_relation P ω z →
      Height.logHeight z / finrank k F ≤
        (finrank ℚ k : ℝ) * d.unit_torsion_decomposition.projective_height_1 (integral_parameter_coordinate V.M d.θ y) +
        Real.log |(discr F : ℝ)| / finrank k F +
        (a + ε) * (Height.logHeight (integral_parameter_coordinate V.M d.θ y) / finrank k F) + C

def number_field_embedding_condition_11 : Prop :=
  number_field_intersection_condition_1 → number_field_extension_condition_11 → regular_differential_of_divisor_condition → number_field_intersection_condition →
    exists_residue_evaluation_alg_hom → AbcStatement_1.chart_fiber_height_condition → number_field_lifting_condition

end w_arith.V.SchemeSetting_1
