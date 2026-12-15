module
public import P.ArithmeticSpecialization_M44687

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open w_arith.exists_symplectic_action_with_shift.Core MvPolynomial IntermediateField

def product_subring_condition {K S : Type} [CommRing K] [CommRing S] (Γ : Subring (K × S)) : Prop := ∀ c, ((0 : K), c) ∈ Γ → c = 0

abbrev integral_coordinates {s : ℕ} (Θ : integral_coordinate_family_1 s) : extension_index s := (extension_index_2 s)⟮(Θ : integral_index_type s)⟯
open Classical in
def field_transform_2 {K : Type} [Field K] (a : K) : K := if a = 0 then 1 else a
section
variable {s : ℕ} {K : extension_index s}
def orbit_coordinate_vector {Adj_101 : Type} (v : Adj_101 → K) (β : Fin s → Option Adj_101) (j : Fin s) : Option (Fin s) → K := fun o => o.elim (extension_index_element K j) (optional_coordinate v β)
structure RootedPolynomialTree {Adj_101 : Type} [DecidableEq Adj_101] (𝒟 : CoordinateDerivations K) (v : Adj_101 → K) (X b : ℕ) (S : Finset (Fin s → Option Adj_101)) where
  root : S
  par : S → S
  pos : S → Fin s
  P : S → MvPolynomial (Option (Fin s)) ℤ
  leading_term_eq_neg_sum_of_root_1 : root.1 = fun _ => none
  interpolation_bound_of_height : ∀ β : S, 𝒟.det (optional_coordinate v β) ≠ 0 ∧ projective_point_field_condition X b (P β)
  edge : ∀ β ≠ root, β.1 (pos β) ≠ none ∧ (par β).1 = Function.update β.1 (pos β) none ∧ aeval (orbit_coordinate_vector v β (pos β)) (P β) = 0 ∧
    aeval (orbit_coordinate_vector v β (pos β)) (pderiv none (P β)) ≠ 0 ∧ aeval (orbit_coordinate_vector v β (pos β)) (pderiv (some (pos β)) (P β)) ≠ 0 ∧
    𝒟.det (optional_coordinate v (par β)) * aeval (orbit_coordinate_vector v β (pos β)) (pderiv none (P β)) =
      -(aeval (orbit_coordinate_vector v β (pos β)) (pderiv (some (pos β)) (P β)) * 𝒟.det (optional_coordinate v β))
  full : ∀ H : Fin s → Adj_101, 𝒟.det (fun a => v (H a)) ≠ 0 → ∃ π : Equiv.Perm (Fin s), (fun a => some (H (π a))) ∈ S
variable {d : ℕ} {S : Finset (Frame d s)}
def eval_tensor_density (ζ : K) (x : Fin d → K) (b : TensorDensityOperator d) : K := field_transform_2 (b.val ζ x)
def matrix_index_equiv (β : S) (i : Fin s) : frame_family_type d s S := (false, (β.1 i).elim (.inl i) fun b => .inr (.inl b))
def coordinate_frame (i : Fin d) : frame_family_type d s S := (false, .inr (.inr (.inr (.inl (i, false)))))
def canonical_frame_family : frame_family_type d s S := (false, .inr (.inr (.inr (.inr (.inr (.inl ()))))))
def frame_component (β : S) (k : Fin 3) : frame_family_type d s S := (false, .inr (.inr (.inr (.inr (.inr (.inr (β, k)))))))
def RootedPolynomialTree.theta_coordinate_products {𝒟 : CoordinateDerivations K} {ζ : K} {x : Fin d → K} {X b : ℕ} (𝒯 : RootedPolynomialTree 𝒟 (eval_tensor_density ζ x) X b S) (φ : frame_family_type d s S) : K :=
  let a : K := φ.2.elim (extension_index_element K) <| Sum.elim (eval_tensor_density ζ x) <| Sum.elim (fun c => field_transform_2 (c.exists_valuation_adapted_coordinates ζ x)) <|
    Sum.elim (fun p => if p.2 then 1 - x p.1 else x p.1) <| Sum.elim (fun p => field_transform_2 (𝒟.D p.2 (x p.1))) <| Sum.elim (fun _ => ζ) fun p =>
      ![field_transform_2 (aeval (orbit_coordinate_vector (eval_tensor_density ζ x) p.1 (𝒯.pos p.1)) (pderiv none (𝒯.P p.1)))⁻¹,
        field_transform_2 (aeval (orbit_coordinate_vector (eval_tensor_density ζ x) p.1 (𝒯.pos p.1)) (pderiv (some (𝒯.pos p.1)) (𝒯.P p.1)))⁻¹,
        (∏ i, optional_coordinate (eval_tensor_density ζ x) p.1 i) / 𝒟.det (optional_coordinate (eval_tensor_density ζ x) p.1)] p.2
  if φ.1 then a⁻¹ else a
end
def ArithmeticSpecialization_1.conj {X b s d t c} (𝔽 : ArithmeticSpecialization_1 X b s d t c) (i : Fin d) : integral_coordinates 𝔽.Θ := ⟨𝔽.y i, (𝔽.hy i).1⟩ / (𝔽.g₀ : integral_coordinates 𝔽.Θ)
def ArithmeticSpecialization_1.roots_of_unity_eq_of_dist_lt_one {X b s d t c} (𝔽 : ArithmeticSpecialization_1 X b s d t c) : integral_coordinates 𝔽.Θ := ⟨𝔽.ζ, 𝔽.hζ.1⟩
def presentation_transform_complexity_bounds (G : ℕ → ℕ) : Prop := ∀ (X b₀ b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) (𝔽 : ArithmeticSpecialization_1 X b₀ s d t c), 2 ≤ X → b₀ ≤ b → s ≤ b → d ≤ b →
  ∀ a : TensorDensityOperator d, IsFractionFieldImage X (G b) (eval_tensor_density 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj a) ∧ IsFractionFieldImage X (G b) (field_transform_2 (a.exists_valuation_adapted_coordinates 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj))
def theta_products_nonzero_and_fraction_field_image (G : ℕ → ℕ) : Prop := ∀ (X b₀ b₁ b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) (𝔽 : ArithmeticSpecialization_1 X b₀ s d t c) (𝒟 : CoordinateDerivations (integral_coordinates 𝔽.Θ))
  (S : Finset (Frame d s)) (𝒯 : RootedPolynomialTree 𝒟 (eval_tensor_density 𝔽.roots_of_unity_eq_of_dist_lt_one 𝔽.conj) X b₁ S), 2 ≤ X → b₀ ≤ b → b₁ ≤ b → s ≤ b → d ≤ b →
  (∀ i, c i ≠ 0 ∧ c i ≠ 1) → ∀ φ, 𝒯.theta_coordinate_products φ ≠ 0 ∧ IsFractionFieldImage X (G b) (𝒯.theta_coordinate_products φ)
structure CompatiblePolynomialPresentation {X b s d : ℕ} {S : Finset (Frame d s)} {Θ : integral_coordinate_family_1 s} {f : frame_family_type d s S → integral_coordinates Θ} (R : BoundedSimpleExtensionPresentation X b Θ f)
    (𝓜 : ProjectiveImageCriterion Empty s (frame_family_type d s S) S) : Prop where
  dl : 𝓜.dl = rename .inr R.dl
  W : 𝓜.W = (minpoly (integral_parameter_space s) Θ).map (rename .inr).toRingHom
  el : ∀ φ, 𝓜.el φ = (R.el φ).map (rename .inr).toRingHom
  mp : ∀ φ, 𝓜.mp φ = (minpoly (integral_parameter_space s) (Polynomial.aeval Θ (R.el φ))).map (rename .inr).toRingHom
  index : 𝓜.fr = matrix_index_equiv ∧ 𝓜.normalized_coordinate_ratio = fun β => frame_component β 2
def intermediate_field_bound_condition_5 : Prop := ∀ (X b₁ b₂ n s d : ℕ) (Θ : integral_coordinate_family_1 s) (𝒟 : CoordinateDerivations (integral_coordinates Θ)) (ζ : integral_coordinates Θ) (x : Fin d → integral_coordinates Θ) (S : Finset (Frame d s))
  (𝒯 : RootedPolynomialTree 𝒟 (eval_tensor_density ζ x) X b₁ S) (R : BoundedSimpleExtensionPresentation X b₂ Θ 𝒯.theta_coordinate_products), 2 ≤ X → b₁ ≤ n → b₂ ≤ n → (∀ φ, 𝒯.theta_coordinate_products φ ≠ 0) →
  ∃ 𝓜 : ProjectiveImageCriterion Empty s (frame_family_type d s S) S, projective_model_bound X n 𝓜 ∧ 𝓜.PolynomialTraceRealization Empty.elim ∧ CompatiblePolynomialPresentation R 𝓜
def embedding_stabilizer_condition : Prop := ∀ (X b₀ b n s d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)) (t : Fin s → ℚ)
  (𝔽 : ArithmeticSpecialization_1 X b₀ s d t fun i => σ i x₀) (S : Finset (Frame d s)) (f : frame_family_type d s S → integral_coordinates 𝔽.Θ) (R : BoundedSimpleExtensionPresentation X b 𝔽.Θ f)
  (𝓜 : ProjectiveImageCriterion Empty s (frame_family_type d s S) S), Module.finrank ℚ F = d → (b₀ + d).factorial ≤ n → CompatiblePolynomialPresentation R 𝓜 → 𝓜.PolynomialTraceRealization Empty.elim →
  aeval t R.δ ≠ 0 → (∀ i, f (coordinate_frame i) = 𝔽.conj i) → f canonical_frame_family = 𝔽.roots_of_unity_eq_of_dist_lt_one →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (σ' : Fin d ≃ (F →ₐ[ℚ] L)) (ϑ : L) (Γ : Subring (integral_coordinates 𝔽.Θ × L)),
    SeparatingTraceRealization 𝓜 n t L ϑ ∧ product_subring_condition Γ ∧ (∀ φ, (f φ, 𝓜.val Empty.elim t ϑ φ) ∈ Γ) ∧
    (∀ i, 𝓜.val Empty.elim t ϑ (coordinate_frame i) = σ' i x₀) ∧ IsPrimitiveRoot (𝓜.val Empty.elim t ϑ canonical_frame_family) d.factorial
def number_field_extension_condition_76 : Prop := ∀ (X b s d : ℕ) (K : extension_index s) (𝒟 : CoordinateDerivations K) (ζ : K) (x : Fin d → K) (S : Finset (Frame d s))
  (𝒯 : RootedPolynomialTree 𝒟 (eval_tensor_density ζ x) X b S) (L : Type) [Field L] (Γ : Subring (K × L)) (w : frame_family_type d s S → L),
  product_subring_condition Γ → (∀ φ, 𝒯.theta_coordinate_products φ ≠ 0 ∧ (𝒯.theta_coordinate_products φ, w φ) ∈ Γ) → ζ ^ d.factorial = 1 → IsPrimitiveRoot (w canonical_frame_family) d.factorial →
  (∀ j, ∃ P : MvPolynomial (Fin d) ℤ, aeval x P = extension_index_element K j) →
  ∃ (g : Fin d → Fin s → L) (A : Fin s → Fin d), DifferentialCoordinateSystem (w canonical_frame_family) (fun i => w (coordinate_frame i)) g ∧ (Matrix.of fun a => g (A a)).det ≠ 0 ∧
    ∀ H : Fin s → TensorDensityOperator d, complement_jacobian (w canonical_frame_family) (fun i => w (coordinate_frame i)) g H ≠ 0 → ∃ (β : S) (π : Equiv.Perm (Fin s)),
      (∀ a, w (matrix_index_equiv β a) = (H (π a)).val (w canonical_frame_family) fun i => w (coordinate_frame i)) ∧
      (w (frame_component β 2) * complement_jacobian (w canonical_frame_family) (fun i => w (coordinate_frame i)) g H) ^ 2 = 1
def algebraic_compatibility_condition : Prop := ∀ G : ℕ → ℕ, Monotone G → arithmetic_point_stability → intermediate_field_integrality_2 → is_field_bound G → nonempty_coordinate_derivations → FilteredUnitFamily G → field_extension_growth_condition_2 G →
  presentation_transform_complexity_bounds G → theta_products_nonzero_and_fraction_field_image G → intermediate_field_bound_condition_5 → embedding_stabilizer_condition → number_field_extension_condition_76 → sequence_predicate_principle growth_majorant_condition

def intermediate_field_hypothesis_3 : Prop :=
  arithmetic_point_stability → nonempty_coordinate_derivations → sequence_predicate_principle integral_complexity_bound → sequence_predicate_principle tensor_density_laurent_representation_bound → sequence_predicate_principle presentation_transform_complexity_bounds

def intermediate_field_condition_34 : Prop :=
  intermediate_field_integrality_2 → arithmetic_point_stability → sequence_predicate_principle integral_complexity_bound → sequence_predicate_principle presentation_transform_complexity_bounds → sequence_predicate_principle theta_products_nonzero_and_fraction_field_image

def level_condition : Prop := field_embedding_condition_1 → embedding_stabilizer_condition

def number_field_extension_condition_126 : Prop := intermediate_integrality_condition → intermediate_field_condition_65 → field_extension_condition_7 → field_generation_condition_7 → number_field_extension_condition_76

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
