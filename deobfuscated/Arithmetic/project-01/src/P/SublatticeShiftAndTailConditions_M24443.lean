import P.TranslatedThresholdFamily_M90764

noncomputable section

open MvPolynomial NumberField IsDedekindDomain IsLocalRing SmoothHypersurfaces_1

namespace ProjectiveVarieties_1

section Defs
variable {s N n a : ℕ} {A L : Type} [CommRing A] [Field L]

def Flat (I : Ideal (is_polynomial_map N A)) : Prop := ∀ (u : A) f, u ≠ 0 → C u * f ∈ I → f ∈ I

def local_polynomial_ideal_condition [IsLocalRing A] (I : Ideal (is_polynomial_map N A)) : Prop := ∀ l : Fin N → A, (∃ i, IsUnit (l i)) →
  ∃ Q P : Ideal (is_polynomial_map N A), Q.IsPrime ∧ P.IsPrime ∧ I ≤ Q ∧ Q ≤ P ∧ (∀ u, C u ∈ Q → u = 0) ∧
    (maximalIdeal A).map C ≤ P ∧ ∑ i, C (l i) * X i ∉ P ∧ ∀ f ∈ P, ∃ h ∉ P, h * f ∈ I ⊔ (maximalIdeal A).map C

def ideal_pair_compatibility (e e' : ℕ) (I I' : Ideal (is_polynomial_map N A)) (γ γ' : map_111 N n a A) (ι : A →+* L) (g : Matrix (Fin N) (Fin N) L)
    (c₀ : L) : Prop := ∀ (k : Type) [Field k] (φ : L →+* k) (x) (w : Fin (n + 1) → Fin N → k), power_series_evaluation_condition I (φ.comp ι) x →
  IntegralDifferentialBasis I (φ.comp ι) x w → power_series_evaluation_condition I' (φ.comp ι) ((g.map φ).mulVec x) ∧
    IntegralDifferentialBasis I' (φ.comp ι) ((g.map φ).mulVec x) (fun i => (g.map φ).mulVec (w i)) ∧ ∀ c, Val e γ (φ.comp ι) x w c →
      Val e' γ' (φ.comp ι) ((g.map φ).mulVec x) (fun i => (g.map φ).mulVec (w i)) (φ c₀ * c)

def satisfies_hypersurface_equations (O : ValuationSubring L) (F : matrix_coordinate_polynomial s N L) : Prop := (∀ α, F.coeff α ∈ O) ∧ ∃ α, O.valuation (F.coeff α) = 1

def valuation_polynomial_bounds (n d a b : ℕ) (O : ValuationSubring L) (F : matrix_coordinate_polynomial s N L) : Prop :=
  satisfies_hypersurface_equations O F ∧ IntegralProjectiveFamily n d a b ((eval_eq_zero_of_mapped_theta_vanishing d F).comap (map O.subtype))

def valuative_polynomial_bound_2 (n d a b : ℕ) (O : ValuationSubring L) (F : matrix_coordinate_polynomial s N L) : Prop := satisfies_hypersurface_equations O F ∧ ∃ I : Ideal (is_polynomial_map N O),
  exists_nsmul_mem_lattice_span (I.map (map O.subtype)) = eval_eq_zero_of_mapped_theta_vanishing d F ∧ local_polynomial_ideal_condition I ∧ ∃ e γ, ExponentialIntegrabilityBounds n a b e I γ

def ultrafilter_bounded (F : matrix_coordinate_polynomial s N L) : Prop := ∀ (K : Type) [Field K] [Algebra L K] (O : ValuationSubring K)
  [PerfectField (ResidueField O)] (g : GL (Fin N) K), Over L O →
    matrix_action_on_polynomial g.val (map (algebraMap L K) F) = map (algebraMap L K) F → ∀ i j, g.val i j ∈ O

end Defs

def nonzero_val_witness_condition : Prop := ∀ (N n a e : ℕ) (A k : Type) [CommRing A] [Field k] (γ : map_111 N n a A) (φ : A →+* k) (x : Fin N → k)
  (w : Fin (n + 1) → Fin N → k), (∀ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k) c,
    Val e γ φ x (fun i => ∑ j, M i j • w j) c ↔ Val e γ φ x w (c * M.det ^ a)) ∧
  (x ≠ 0 → LinearIndependent k w → ∀ c c', Val e γ φ x w c → Val e γ φ x w c' → c = c') ∧
  ∀ b I, ExponentialIntegrabilityBounds n a b e I γ → (∀ c t, Val e γ φ x w c → Val e γ φ (t • x) (fun i => t • w i) (t ^ b * c)) ∧
    (power_series_evaluation_condition I φ x → IntegralDifferentialBasis I φ x w → ∃ c, c ≠ 0 ∧ Val e γ φ x w c)

def local_ideal_condition_of_flat_projective_family : Prop := ∀ (N n d a b : ℕ) (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] (I : Ideal (is_polynomial_map N A)),
  IntegralProjectiveFamily n d a b I → Flat I → local_polynomial_ideal_condition I

def local_ideal_condition_of_polynomial_directions : Prop := ∀ (N c : ℕ) (A J : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [Fintype J]
  (G : J → is_polynomial_map N A), polynomial_map_family_bound c G → polynomial_direction_condition_1 (gen G) → local_polynomial_ideal_condition (gen G)

def ideal_bound_condition_2 : Prop := ∀ (N : ℕ) (k E : Type) [Field k] [Field E] [Algebra k E] (x w : Fin N → E),
  IntermediateField.adjoin k (Set.range x) = ⊤ → (∀ f : is_polynomial_map N k, aeval x f = 0 → ∑ i, aeval x (pderiv i f) * w i = 0) →
    ∃ D : Derivation k E E, ∀ i, D (x i) = w i

def binary_polynomial_value_condition_1 : Prop := ∀ (N n : ℕ) (k E : Type) [Field k] [PerfectField k] [Field E] [Algebra k E] (P : Ideal (is_polynomial_map N k))
  (x : Fin N → E) (D : Fin (n + 1) → Derivation k E E), P.IsPrime → (∀ (K : Type) [Field K] (φ : k →+* K) y,
    power_series_evaluation_condition P φ y → ∃ w : Fin (n + 1) → Fin N → K, IntegralDifferentialBasis P φ y w) → (∀ f ∈ P, aeval x f = 0) →
  LinearIndependent E (fun i j => D i (x j)) → ∀ f, aeval x f = 0 → f ∈ P

def number_field_ideal_hypothesis_2 : Prop := ∀ (N n d a b : ℕ) (L ι : Type) [Field L] [Fintype ι] (I : Ideal (is_polynomial_map N L)) (u v : ι → is_polynomial_map N L)
  (r : ℕ), IntegralProjectiveFamily n d a b I → (∀ i, (u i).IsHomogeneous r ∧ (v i).IsHomogeneous r) →
  (∀ i j, u i * v j - u j * v i ∈ I) →
  (∀ (k : Type) [Field k] (φ : L →+* k) x, power_series_evaluation_condition I φ x → ∃ i, eval₂ φ x (v i) ≠ 0) → ∃ c : L, ∀ i, u i - C c * v i ∈ I

def characteristic_radius_condition : Prop := ∀ (N n d a b e e' : ℕ) (A L : Type) [CommRing A] [Field L] (ι : A →+* L) (I I' : Ideal (is_polynomial_map N A))
  (γ γ' : map_111 N n a A) (g : GL (Fin N) L), ExponentialIntegrabilityBounds n a b e I γ → ExponentialIntegrabilityBounds n a b e' I' γ' →
  IntegralProjectiveFamily n d a b (exists_nsmul_mem_lattice_span (I.map (map ι))) → exists_nsmul_mem_lattice_span (I.map (map ι)) = move g (exists_nsmul_mem_lattice_span (I'.map (map ι))) →
    ∃ c₀, ideal_pair_compatibility e e' I I' γ γ' ι g.val c₀

def integral_tangent_generators_exist : Prop := ∀ (N n a b e : ℕ) (A F : Type) [CommRing A] [Field F] (O : ValuationSubring F) (f : A →+* O)
  (I : Ideal (is_polynomial_map N A)) (γ : map_111 N n a A) (x : Fin N → O), ExponentialIntegrabilityBounds n a b e I γ → (∃ i, IsUnit (x i)) →
  (∀ g ∈ I, eval₂ f x g = 0) → ∃ (w : Fin (n + 1) → Fin N → O) (c : Oˣ), Val e γ f x w c.val ∧
    IntegralDifferentialBasis I (O.subtype.comp f) (fun i => x i) (fun i j => w i j) ∧
    IntegralDifferentialBasis I ((residue O).comp f) (fun i => residue O (x i)) (fun i j => residue O (w i j)) ∧
    ∀ v : Fin N → O, (fun i => (v i : F)) ∈ tangent_1 I (O.subtype.comp f) (fun i => x i) →
      ∃ m : Fin (n + 1) → O, v = ∑ i, m i • w i

def valuation_bound_and_det_unit_condition : Prop := ∀ (N n d a b e e' : ℕ) (L : Type) [Field L] (O : ValuationSubring L)
  [PerfectField (ResidueField O)] (I I' : Ideal (is_polynomial_map N O)) (γ γ' : map_111 N n a O) (g : Matrix (Fin N) (Fin N) O) (c₀ : L),
  ExponentialIntegrabilityBounds n a b e I γ → ExponentialIntegrabilityBounds n a b e' I' γ' → local_polynomial_ideal_condition I → (∃ i j, IsUnit (g i j)) →
  ideal_pair_compatibility e e' I I' γ γ' O.subtype (g.map O.subtype) c₀ →
    1 ≤ O.valuation c₀ ∧ (0 < a → O.valuation c₀ = 1 → IntegralProjectiveFamily n d a b I' → IsUnit g.det)

def FilteredValuationUnit : Prop := ∀ (N n d a b e : ℕ) (L : Type) [Field L] (O : ValuationSubring L) [PerfectField (ResidueField O)]
  (I I' : Ideal (is_polynomial_map N O)) (γ : map_111 N n a O) (g : GL (Fin N) L), 0 < a → ExponentialIntegrabilityBounds n a b e I γ → local_polynomial_ideal_condition I →
  IntegralProjectiveFamily n d a b I' → Flat I' → exists_nsmul_mem_lattice_span (I.map (map O.subtype)) = move g (exists_nsmul_mem_lattice_span (I'.map (map O.subtype))) →
    ∃ t : Lˣ, ∀ i j, (t : L) * g.val i j ∈ O ∧ (t : L)⁻¹ * (g⁻¹).val i j ∈ O

def field_extension_type : Prop := ∀ (N : ℕ) (K L : Type) [Field K] [Field L] [Algebra K L] (O : ValuationSubring K)
  (O' : ValuationSubring L) (f : O →+* O') (I : Ideal (is_polynomial_map N K)), (∀ x : O, (f x : L) = algebraMap K L x) →
    (I.comap (map O.subtype)).map (map O.subtype) = I ∧
    (I.map (map (algebraMap K L))).comap (map O'.subtype) = (I.comap (map O.subtype)).map (map f)

def bounded_sum_intermediate_field_condition : Prop := ∀ (s N n d a b : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (F : matrix_coordinate_polynomial s N K), matrix_polynomial_degree_bound d F →
  (F ≠ 0 → (∃ u : Kˣ, satisfies_hypersurface_equations O (C (u : K) * F)) ∧ (IntegralProjectiveFamily n d a b (eval_eq_zero_of_mapped_theta_vanishing d F) → valuation_polynomial_bounds n d a b ⊤ F)) ∧
  (∀ (u : Kˣ) (g : GL (Fin N) K), eval_eq_zero_of_mapped_theta_vanishing d (C (u : K) * matrix_action_on_polynomial g.val F) = move g (eval_eq_zero_of_mapped_theta_vanishing d F)) ∧
  (valuation_polynomial_bounds n d a b O F → valuative_polynomial_bound_2 n d a b O F ∧ (∀ (u : K) (g : GL (Fin N) K), O.valuation u = 1 →
      (∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) → valuation_polynomial_bounds n d a b O (C u * matrix_action_on_polynomial g.val F)) ∧
    ∀ (L : Type) [Field L] [Algebra K L] (O' : ValuationSubring L), O'.comap (algebraMap K L) = O →
      valuation_polynomial_bounds n d a b O' (map (algebraMap K L) F))

def bounded_sum_dedekind_extension_condition : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] (O : ValuationSubring L) [PerfectField (ResidueField O)]
  (F : matrix_coordinate_polynomial s N L) (u : Lˣ) (g : GL (Fin N) L), 0 < a → 0 < d → matrix_polynomial_degree_bound d F → valuation_polynomial_bounds n d a b O F →
  valuative_polynomial_bound_2 n d a b O (C (u : L) * matrix_action_on_polynomial g.val F) → valuation_polynomial_bounds n d a b O (C (u : L) * matrix_action_on_polynomial g.val F) ∧
    (u = 1 → ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O)

def nilpotent_eq_zero_of_transform_eq_zero : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (F : matrix_coordinate_polynomial s N k)
  (Y : Matrix (Fin N) (Fin N) k), (q : k) ≠ 0 → matrix_polynomial_degree_bound d F → ultrafilter_bounded F → IsNilpotent Y → transform_matrix_polynomial Y F = 0 → Y = 0

def dedekind_domain_field_condition_2 : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (F : matrix_coordinate_polynomial s N k) (y : Fin N → k),
  (q : k) ≠ 0 → matrix_polynomial_degree_bound d F → ultrafilter_bounded F → transform_matrix_polynomial (Matrix.diagonal y) F = 0 → y = 0

def matrix_annihilator_diagonal_nilpotent_split : Prop := ∀ (s N d : ℕ) (k : Type) [Field k] [IsAlgClosed k] (F : matrix_coordinate_polynomial s N k) (Y : Matrix (Fin N) (Fin N) k),
  matrix_polynomial_degree_bound d F → transform_matrix_polynomial Y F = 0 → ∃ (g : GL (Fin N) k) (y : Fin N → k) (Z : Matrix (Fin N) (Fin N) k), IsNilpotent Z ∧
    Y = g.val * (Matrix.diagonal y + Z) * (g⁻¹).val ∧ transform_matrix_polynomial (Matrix.diagonal y) (matrix_action_on_polynomial g.val F) = 0 ∧
      transform_matrix_polynomial Z (matrix_action_on_polynomial g.val F) = 0

def Stab : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (n a b : ℕ) (k : Type) [Field k] (F : matrix_coordinate_polynomial s N k), (q : k) ≠ 0 → 0 < a →
  0 < d → matrix_polynomial_degree_bound d F → F ≠ 0 → IntegralProjectiveFamily n d a b (eval_eq_zero_of_mapped_theta_vanishing d F) → ∃ I, (weighted_partial_coeff_matrix I F).det ≠ 0

def mem_span_iff_map_mem_and_homogeneous : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] [CharZero L] (O : ValuationSubring L) (F : matrix_coordinate_polynomial s N O),
  cone_transform_condition n d a b (map O.subtype F) → satisfies_hypersurface_equations O (map O.subtype F) → ∀ f : is_polynomial_map N O,
    f ∈ Submodule.span O (Set.range (exists_ratio_generators d F)) ↔ map O.subtype f ∈ eval_eq_zero_of_mapped_theta_vanishing d (map O.subtype F) ∧ f.IsHomogeneous d

def uniform_iterated_derivative_bound : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (n a b : ℕ) (L : Type) [Field L] [CharZero L]
  (O : ValuationSubring L) (F : matrix_coordinate_polynomial s N L), 0 < a → O.valuation (q : L) = 1 → cone_transform_condition n d a b F → valuation_polynomial_bounds n d a b O F →
    iterated_derivative_bound (N - (n + 1)) d O F

def projective_ideal_eq_bot_or_cone_presentation : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (is_polynomial_map N K)), 0 < a →
  IntegralProjectiveFamily n d a b I → linear_form_gluing_mod_ideal I →
    I = ⊥ ∨ ∃ s < (bounded_family_indices N d).card, ∃ F : matrix_coordinate_polynomial s N K, cone_transform_condition n d a b F ∧ eval_eq_zero_of_mapped_theta_vanishing d F = I

def matrix_entry_size_of_polynomial_action : Prop := ∀ s N d r : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (F : matrix_coordinate_polynomial s N L) (g : GL (Fin N) L)
  (H : ℝ), Module.finrank ℚ L ≤ r → 1 ≤ H → matrix_polynomial_degree_bound d F → (∃ I, (weighted_partial_coeff_matrix I F).det ≠ 0) →
  (∀ α, Pol_100 H (F.coeff α) ∧ Pol_100 H ((matrix_action_on_polynomial g.val F).coeff α)) → ∀ i j, Pol_100 (c * H ^ c) (g.val i j)

def SublatticeShiftAndTailConditions : Prop := ∀ s N n d a b r : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (F : matrix_coordinate_polynomial s N L) (H : ℝ),
  Module.finrank ℚ L ≤ r → 1 ≤ H → cone_transform_condition n d a b F → (∀ α, arithmetic_point_condition H (F.coeff α)) → ∃ D : ℕ, 0 < D ∧
    (D : ℝ) ≤ c * H ^ c ∧ ∀ O : ValuationSubring L, O.valuation (D : L) = 1 → valuative_polynomial_bound_2 n d a b O F

def SearchEncodingBounds : Prop := (∀ (L : Type) [Field L] [NumberField L] (O : ValuationSubring L), PerfectField (ResidueField O)) ∧
  ∀ s N d : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (F : matrix_coordinate_polynomial s N L) (H : ℝ), matrix_polynomial_degree_bound d F → 1 ≤ H →
    (∀ (g : Matrix (Fin N) (Fin N) L), (∀ α, arithmetic_point_condition H (F.coeff α)) → (∀ i j, arithmetic_point_condition H (g i j)) →
      ∀ α, arithmetic_point_condition (c * H ^ c) ((matrix_action_on_polynomial g F).coeff α)) ∧
    (0 < d → (∀ α, Pol_100 H (F.coeff α)) → ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ c * H ^ c ∧
      ∀ α, arithmetic_point_condition (c * H ^ c) ((C ((t : L) ^ ((s + 1) * d)) * F).coeff α))

def polynomial_bound_of_iterated_derivative_bounds (a b : ℕ) : Prop := ∀ s N n d r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (M : ℕ) (F : matrix_coordinate_polynomial s N K), 0 < M → cone_transform_condition n d a b F →
    (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → iterated_derivative_bound (N - (n + 1)) d O F) → bounded_number_field_polynomial c M F

def ideal_parameter_bound (a b : ℕ) : Prop := ∀ s N n d r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (M : ℕ) (F : matrix_coordinate_polynomial s N K), 0 < M → cone_transform_condition n d a b F →
    (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → valuation_polynomial_bounds n d a b O F) →
      ∃ g : GL (Fin N) K, ∀ α, arithmetic_point_condition (c * ((M : ℝ) * |(discr K : ℝ)|) ^ c) ((matrix_action_on_polynomial g.val F).coeff α)

def absolute_value_sum_dedekind_condition : Prop := ∀ s N n d a b r : ℕ, 0 < a → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (F : matrix_coordinate_polynomial s N K), cone_transform_condition n d a b F →
    IntegralProjectiveFamily n d a b (eval_eq_zero_of_mapped_theta_vanishing d F) → (∀ v ∉ S, GoodReduction_1 n d a b (v.valuation K).valuationSubring (eval_eq_zero_of_mapped_theta_vanishing d F)) →
      ∃ (u : Kˣ) (g : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ c * |(discr K : ℝ)| ^ c ∧ ∀ O : ValuationSubring K,
        O.valuation ((t * ∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : K) = 1 → valuation_polynomial_bounds n d a b O (C (u : K) * matrix_action_on_polynomial g.val F)

end ProjectiveVarieties_1
