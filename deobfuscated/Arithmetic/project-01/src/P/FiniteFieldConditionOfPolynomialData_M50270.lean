module
public import P.WittTransformOfLinearIndependent_M60335

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open MvPolynomial w_arith.number_field_valuation_condition_1 TensorProduct valuation_level_condition

def multivariate_relation_condition_3 : Prop :=
  ∀ (B T ι : Type) [CommRing B] [CommRing T] [Algebra B T] [LinearOrder ι]
    (𝔞 : Ideal (MvPolynomial ι B)) (q m : ℕ),
    curve_open_pair_data.witt_growth_condition (curve_open_pair_data.tensor_mul_var 𝔞 (Unit →₀ T)) (curve_open_pair_data.tensor_degree_filtration 𝔞 (Unit →₀ T)) q m →
      quotient_homogeneous_piece_growth (𝔞.map (MvPolynomial.map (algebraMap B T))) q m

def multivariate_polynomial_condition_90 : Prop :=
  ∀ (B K ι T L : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
    [CommRing L] [Algebra B L] (y : ι → K) (j : T →ₐ[B] L), Function.Injective j →
    (∀ c, Module.Flat B (exists_chart_for_parameter_fiber B y c)) → chart_ratios_regular_after_base_change B L y → chart_ratios_regular_after_base_change B T y

def polynomial_transform_condition_9 : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K),
    (∀ a, y a ≠ 0) → chart_ratios_regular_after_base_change B T y → coordinate_tuple_condition B T y

def polynomial_chart_coordinate_space : Prop :=
  ∀ (B K ι T A : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
    [CommRing A] (y : ι → K) (hy : ∀ a, y a ≠ 0) (o : ι) (x : T →+* A) (e : exists_chart_for_parameter_fiber B y o →+* A),
    coordinate_tuple_condition B T y → (∀ b, e (algebraMap B _ b) = x (algebraMap B T b)) →
      ∃ e' : coordinate_subalgebra T (tensor_coordinate_unit_1 B T hy o) o →+* A, ∀ w, e' (algebraMap T _ w) = x w

def polynomial_family_bound_6 : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (c : ι), (∀ a, y a ≠ 0) → coordinate_tuple_condition_2 B y →
    RingHom.ker (aeval (R := T) fun a =>
      (1 : T) ⊗ₜ[B] (⟨_, div_coordinate_mem_chart_1 y a c⟩ : exists_chart_for_parameter_fiber B y c)) =
        evaluation_ideal B T y ⊔ Ideal.span {X c - 1}

def number_field_polynomial_hypothesis_2 : Prop :=
  ∀ (T ι : Type) [CommRing T] (𝔟 : Ideal (MvPolynomial ι T)) (c : ι) (d : ℕ)
    (G : MvPolynomial ι T), (∀ H ∈ 𝔟, ∀ m, homogeneousComponent m H ∈ 𝔟) → G.IsHomogeneous d →
    G ∈ 𝔟 ⊔ Ideal.span {X c - 1} → ∃ N : ℕ, X c ^ N * G ∈ 𝔟

def polynomial_evaluation_condition_41 : Prop :=
  ∀ (B T ι : Type) [CommRing B] [CommRing T] (φ : B →+* T) (𝔞 : Ideal (MvPolynomial ι B)),
    (∀ H ∈ 𝔞, ∀ m, homogeneousComponent m H ∈ 𝔞) →
      ∀ H ∈ 𝔞.map (MvPolynomial.map φ), ∀ m, homogeneousComponent m H ∈ 𝔞.map (MvPolynomial.map φ)

def polynomial_saturation_condition : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (hy : ∀ a, y a ≠ 0) (o : ι), coordinate_tuple_condition_2 B y → coordinate_tuple_condition B T y →
      HomogeneousVanishingPoint (evaluation_ideal B T y) (tensor_coordinate_unit_1 B T hy o)

def arithmetic_lifting_condition_1 : Prop :=
  polynomial_family_bound_6 → number_field_polynomial_hypothesis_2 → polynomial_evaluation_condition_41 → polynomial_saturation_condition

def polynomial_size_condition_14 : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (hy : ∀ a, y a ≠ 0) (o : ι) (m : ℕ), coordinate_tuple_condition_2 B y →
    (∀ G : MvPolynomial ι T, G.IsHomogeneous m →
      aeval (fun a => (tensor_coordinate_unit_1 B T hy o a : T ⊗[B] witt_transform_of_linear_independent B y)) G = 0 →
        G ∈ evaluation_ideal B T y) →
      Function.Injective ((coordinate_estimate_map B y o m).baseChange T)

def polynomial_generation_condition_5 : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (hy : ∀ a, y a ≠ 0) (o : ι) (m : ℕ) (z : T ⊗[B] witt_transform_of_linear_independent B y),
    (z ∈ LinearMap.range ((coordinate_estimate_map B y o m).baseChange T) ↔ ∃ G : MvPolynomial ι T,
      G.IsHomogeneous m ∧ aeval (fun a => (tensor_coordinate_unit_1 B T hy o a : T ⊗[B] witt_transform_of_linear_independent B y)) G = z) ∧
    (z ∈ LinearMap.range ((coordinate_estimate_map B y o m).baseChange T) → ∀ c,
      (((tensor_coordinate_unit_1 B T hy o c)⁻¹ : (T ⊗[B] witt_transform_of_linear_independent B y)ˣ) : T ⊗[B] witt_transform_of_linear_independent B y) ^ m * z ∈
        coordinate_subalgebra T (tensor_coordinate_unit_1 B T hy o) c)

def point_transfer_of_evaluation_ideal_degree : Prop :=
  ∀ (B K ι T L : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
    [CommRing L] [Algebra B L] [Fintype ι] [LinearOrder ι] (y : ι → K) (hy : ∀ a, y a ≠ 0) (o : ι)
    (n : ℕ) (j : T →ₐ[B] L) (e : exists_chart_for_parameter_fiber B y o →+* L), Function.Injective j →
    (∀ b, e (algebraMap B _ b) = algebraMap B L b) → coordinate_tuple_condition_2 B y →
    (∀ c, Module.Flat B (exists_chart_for_parameter_fiber B y c)) → chart_ratios_regular_after_base_change B L y →
    (∀ q m, n ≤ m → quotient_homogeneous_piece_growth (evaluation_ideal B T y) q m) → PointTransferHypotheses B T hy o n

theorem finite_field_condition_of_polynomial_data (h₁ : multivariate_polynomial_condition_90) (h₂ : polynomial_transform_condition_9) (h₃ : polynomial_chart_coordinate_space)
    (h₄ : polynomial_saturation_condition) (h₅ : polynomial_size_condition_14) (h₆ : polynomial_generation_condition_5) (h₇ : polynomial_specialization_condition_30)
    (h₈ : polynomial_specialization_condition_119) : point_transfer_of_evaluation_ideal_degree := by
  intro B K ι T L _ _ _ _ _ _ _ _ _ y hy o n j e hj he hg hf hr wed_100
  have : Nonempty ι := ⟨o⟩
  have hc := h₂ B K ι T y hy (h₁ B K ι T L y j hj hf hr)
  have hx := h₄ B K ι T y hy o hg hc
  refine ⟨fun a b hab => ?_, hc, hx, wed_100, fun m hm =>
    ⟨h₅ B K ι T y hy o m hg (h₈ _ _ _ _ _ m hx (wed_100 0 m hm)), fun z =>
      ⟨fun hz => (h₆ B K ι T y hy o m z).1.2 (h₇ _ _ _ _ _ m hx (wed_100 1 m hm) z hz),
        (h₆ B K ι T y hy o m z).2⟩⟩⟩
  obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := h₃ B K ι T L y hy o j e hc fun b => by simp [he]
  refine hj ((lie_bracket_eq_zero_of_ne a).symm.trans (Eq.trans ?_ (lie_bracket_eq_zero_of_ne b)))
  exact congrArg e' (Subtype.ext hab)

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
