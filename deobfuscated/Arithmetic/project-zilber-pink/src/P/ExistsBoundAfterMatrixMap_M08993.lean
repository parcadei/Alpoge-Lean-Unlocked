module
public import P.FgAdjoinAndIsTranscendenceBasis_M06749

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

structure ApproximateRootTranslations (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] where
  base : B →+* R
  red : S →+* K
  residue_expansion_of_constant : ∀ b, red (algebraMap B S b) = algebraMap R K (base b)
  injective : Function.Injective (algebraMap R K)
  adjoin_range_red_eq_top : Algebra.adjoin R (Set.range red) = ⊤
  lt : n < n'
  local_ideal_lift : ι → Subalgebra B S
  exists_chart_for_parameter_fiber : ι → Subalgebra R K
  overlap : ι → ι → Subalgebra R K
  pole : ι → K
  origin : ι
  homogeneous_coordinate_mem : ∀ c, pole c ∈ exists_chart_for_parameter_fiber c
  pole_origin : pole origin = 1
  reduction_mem_chart : ∀ c, ∀ v ∈ local_ideal_lift c, red v ∈ exists_chart_for_parameter_fiber c
  chart_le_overlap : ∀ c c', exists_chart_for_parameter_fiber c ≤ overlap c c'
  chart_le_overlap_1 : ∀ c c', exists_chart_for_parameter_fiber c' ≤ overlap c c'
  exists_unit : ∀ c v, ∃ τ ∈ local_ideal_lift c, IsUnit τ ∧ τ * v ∈ local_ideal_lift c
  exists_mul_mem : ∀ c c', ∀ v ∈ local_ideal_lift c, ∃ τ ∈ local_ideal_lift c', τ * v ∈ local_ideal_lift c' ∧
    ∃ θ ∈ overlap c c', θ * red τ = 1
  smooth : ∀ c, Algebra.FormallySmooth B (local_ideal_lift c)
  coordinate_derivations_1 : Fin g → Derivation B S S
  field : Fin g → Derivation R K K
  action_red : ∀ a v, field a (red v) = red (coordinate_derivations_1 a v)
  field_mem_fiber : ∀ a c, ∀ z ∈ exists_chart_for_parameter_fiber c, field a z ∈ exists_chart_for_parameter_fiber c
  coframe : Fin g → Ω[S⁄B]
  expand : ∀ v, KaehlerDifferential.D B S v = ∑ a, coordinate_derivations_1 a v • coframe a
  dual : ∀ c a, ∃ (m : ℕ) (u v : Fin m → S), (∀ i, u i ∈ local_ideal_lift c ∧ v i ∈ local_ideal_lift c) ∧
    ∀ b, ∑ i, u i * coordinate_derivations_1 b (v i) = if a = b then 1 else 0
  cech : ∀ h : ι → K, (∀ c c', h c - h c' ∈ overlap c c') →
    ∃ z : K, ∀ c, pole c ^ n * (h c - z) ∈ exists_chart_for_parameter_fiber c

namespace ApproximateRootTranslations

variable {g n n' : ℕ} {ι B S R K B' S' R' K' : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S'] [CommRing R']
  [CommRing K'] [Algebra B' S'] [Algebra R' K']

def exists_polynomial_of_independent_ratios (𝒟 : ApproximateRootTranslations g n n' ι B S R K) (m : ℕ) : Submodule R K where
  carrier := {z | ∀ c, 𝒟.pole c ^ m * z ∈ 𝒟.exists_chart_for_parameter_fiber c}
  add_mem' ha hb c := by rw [mul_add]; exact add_mem (ha c) (hb c)
  zero_mem' c := by rw [mul_zero]; exact zero_mem _
  smul_mem' r z hz c := by rw [mul_smul_comm]; exact (𝒟.exists_chart_for_parameter_fiber c).smul_mem (hz c) r

def filtered_piece_le_homogeneous_image (𝒟 : ApproximateRootTranslations g n n' ι B S R K) : Submodule R (Fin g → K) :=
  Submodule.pi Set.univ fun _ => 𝒟.exists_polynomial_of_independent_ratios n'

theorem pole_pow_mul_mem_chart (𝒟 : ApproximateRootTranslations g n n' ι B S R K) (a : Fin g) (c : ι) {z : K}
    (hz : 𝒟.pole c ^ n * z ∈ 𝒟.exists_chart_for_parameter_fiber c) : 𝒟.pole c ^ n' * 𝒟.field a z ∈ 𝒟.exists_chart_for_parameter_fiber c := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt 𝒟.lt
  have key : 𝒟.pole c ^ n' * 𝒟.field a z = 𝒟.pole c ^ j * (𝒟.pole c * 𝒟.field a (𝒟.pole c ^ n * z)
      - n * (𝒟.pole c ^ n * z) * 𝒟.field a (𝒟.pole c)) := by
    subst hj
    rcases n with _ | n <;> simp [Derivation.leibniz_pow] <;> ring
  rw [key]
  exact mul_mem (pow_mem (𝒟.homogeneous_coordinate_mem c) j) (sub_mem
    (mul_mem (𝒟.homogeneous_coordinate_mem c) (𝒟.field_mem_fiber a c _ hz))
    (mul_mem (mul_mem (natCast_mem _ n) hz) (𝒟.field_mem_fiber a c _ (𝒟.homogeneous_coordinate_mem c))))

def translation_linear_map (𝒟 : ApproximateRootTranslations g n n' ι B S R K) : 𝒟.exists_polynomial_of_independent_ratios n →ₗ[R] 𝒟.filtered_piece_le_homogeneous_image where
  toFun z := ⟨fun a => 𝒟.field a z, fun a _ c => 𝒟.pole_pow_mul_mem_chart a c (z.2 c)⟩
  map_add' z w := by ext a; simp
  map_smul' r z := by ext a; simp

structure CompatibleReductionLift (p : ℕ) (𝒟 : ApproximateRootTranslations g n n' ι B S R K) (ε : R) (δ : B → R) (δ' : S → K) :
    Prop where
  is_frobenius_derivation : FrobeniusDerivation p 𝒟.red (algebraMap R K ε) δ'
  map_algebraMap : ∀ b, δ' (algebraMap B S b) = algebraMap R K (δ b)
  pole_pow_mul_deriv_mem : ∀ c, ∀ v ∈ 𝒟.local_ideal_lift c, 𝒟.pole c ^ n * δ' v ∈ 𝒟.exists_chart_for_parameter_fiber c

def lift_compatibility (p : ℕ) (𝒟 : ApproximateRootTranslations g n n' ι B S R K) (ε : R) (δ : B → R) (ϖ : Fin g → 𝒟.filtered_piece_le_homogeneous_image) :
    Prop :=
  ∃ δ' : S → K, 𝒟.CompatibleReductionLift p ε δ δ' ∧ ∀ v b,
    algebraMap R K ε * 𝒟.red v ^ (p - 1) * 𝒟.field b (𝒟.red v) + 𝒟.field b (δ' v) =
      ∑ a, 𝒟.field a (𝒟.red v) ^ p * (ϖ a : Fin g → K) b

structure RootTranslationMorphism_1 (𝒟 : ApproximateRootTranslations g n n' ι B S R K) (h_arg_11444 : ApproximateRootTranslations g n n' ι B' S' R' K') where
  map_additive_coeffs : R →+* R'
  onFun : K →+* K'
  matrix : Matrix (Fin g) (Fin g) R'
  on_fun_algebra_map : ∀ r, onFun (algebraMap R K r) = algebraMap R' K' (map_additive_coeffs r)
  maps_to_parameter_fiber : ∀ c, ∀ z ∈ 𝒟.exists_chart_for_parameter_fiber c, onFun z ∈ h_arg_11444.exists_chart_for_parameter_fiber c
  map_pole : ∀ c, onFun (𝒟.pole c) = h_arg_11444.pole c
  field_on_fun : ∀ b z, h_arg_11444.field b (onFun z) = ∑ a, matrix b a • onFun (𝒟.field a z)

structure RootTranslationMorphism (𝒟 : ApproximateRootTranslations g n n' ι B S R K) (h_arg_11444 : ApproximateRootTranslations g n n' ι B' S' R' K')
    extends 𝒟.RootTranslationMorphism_1 h_arg_11444 where
  onBase : B →+* B'
  ring_hom : S →+* S'
  map_algebra_map : ∀ b, ring_hom (algebraMap B S b) = algebraMap B' S' (onBase b)
  reduction_commutes : ∀ v, h_arg_11444.red (ring_hom v) = onFun (𝒟.red v)
  map_mem_of_mem : ∀ c, ∀ v ∈ 𝒟.local_ideal_lift c, ring_hom v ∈ h_arg_11444.local_ideal_lift c

def RootTranslationMorphism_1.exists_root_reflection_matrix (𝒟 : ApproximateRootTranslations g n n' ι B S R K) : 𝒟.RootTranslationMorphism_1 𝒟 where
  map_additive_coeffs := .id _
  onFun := .id _
  matrix := 1
  on_fun_algebra_map _ := rfl
  maps_to_parameter_fiber _ _ h := h
  map_pole _ := rfl
  field_on_fun b z := by simp [Matrix.one_apply]

structure CompatibleDegreeFamilies (𝒟 : ApproximateRootTranslations g n n' ι B S R K) where
  graded_pieces : ℤ → Set B
  degree : ℤ → Set S
  algebraMap_mem : ∀ d, ∀ b ∈ graded_pieces d, algebraMap B S b ∈ degree d
  closure_union_eq_top : AddSubgroup.closure (⋃ d, graded_pieces d) = ⊤
  degree_closure_eq_top : AddSubgroup.closure (⋃ d, degree d) = ⊤
  local_member_condition : ∀ c, ∀ v ∈ 𝒟.local_ideal_lift c,
    v ∈ AddSubgroup.closure ((⋃ d, degree d) ∩ 𝒟.local_ideal_lift c)
  twist : ∀ (V : Type) [CommRing V] (ξ : S →+* V) (τ : Vˣ),
    ∃ coordinate_values : S →+* V, ∀ d, ∀ v ∈ degree d, coordinate_values v = (τ ^ d : Vˣ) * ξ v

variable {𝒟 : ApproximateRootTranslations g n n' ι B S R K} {h_arg_11444 : ApproximateRootTranslations g n n' ι B' S' R' K'}

theorem RootTranslationMorphism_1.map_preserves_ratio_space (φ : 𝒟.RootTranslationMorphism_1 h_arg_11444) {m : ℕ} {z : K}
    (hz : z ∈ 𝒟.exists_polynomial_of_independent_ratios m) : φ.onFun z ∈ h_arg_11444.exists_polynomial_of_independent_ratios m := fun c => by
  rw [← φ.map_pole, ← map_pow, ← map_mul]; exact φ.maps_to_parameter_fiber c _ (hz c)

def RootTranslationMorphism_1.push (φ : 𝒟.RootTranslationMorphism_1 h_arg_11444) (ω : 𝒟.filtered_piece_le_homogeneous_image) : h_arg_11444.filtered_piece_le_homogeneous_image :=
  ⟨fun b => ∑ a, φ.matrix b a • φ.onFun ((ω : Fin g → K) a), fun _ _ =>
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (φ.map_preserves_ratio_space (ω.2 a trivial))⟩

@[simp] theorem RootTranslationMorphism_1.push_eq_self (ω : 𝒟.filtered_piece_le_homogeneous_image) : (RootTranslationMorphism_1.exists_root_reflection_matrix 𝒟).push ω = ω := by
  ext b; simp [RootTranslationMorphism_1.push, RootTranslationMorphism_1.exists_root_reflection_matrix, Matrix.one_apply]

theorem RootTranslationMorphism_1.map_translation_linear_map (φ : 𝒟.RootTranslationMorphism_1 h_arg_11444) (z : 𝒟.exists_polynomial_of_independent_ratios n) :
    φ.push (𝒟.translation_linear_map z) = h_arg_11444.translation_linear_map ⟨φ.onFun z, φ.map_preserves_ratio_space z.2⟩ := by
  ext b; exact (φ.field_on_fun b z).symm

def RootTranslationMorphism_1.lift_compatibility (p : ℕ) (φ : 𝒟.RootTranslationMorphism_1 h_arg_11444) (ε' : R') (δ' : B → R')
    (h_loc_19683 : Fin g → h_arg_11444.filtered_piece_le_homogeneous_image) : Prop :=
  ∃ η : S → K', FrobeniusDerivation p (φ.onFun.comp 𝒟.red) (algebraMap R' K' ε') η ∧
    (∀ b, η (algebraMap B S b) = algebraMap R' K' (δ' b)) ∧
    (∀ c, ∀ v ∈ 𝒟.local_ideal_lift c, h_arg_11444.pole c ^ n * η v ∈ h_arg_11444.exists_chart_for_parameter_fiber c) ∧
    ∀ v b, algebraMap R' K' ε' * φ.onFun (𝒟.red v) ^ (p - 1) * h_arg_11444.field b (φ.onFun (𝒟.red v)) +
      h_arg_11444.field b (η v) = ∑ a, h_arg_11444.field a (φ.onFun (𝒟.red v)) ^ p * (h_loc_19683 a : Fin g → K') b

theorem lift_compatibility.exists_root_reflection_matrix {p : ℕ} {ε : R} {δ : B → R} {ϖ : Fin g → 𝒟.filtered_piece_le_homogeneous_image}
    (h : 𝒟.lift_compatibility p ε δ ϖ) : (RootTranslationMorphism_1.exists_root_reflection_matrix 𝒟).lift_compatibility p ε δ ϖ :=
  let ⟨η, hη, e⟩ := h
  ⟨η, hη.is_frobenius_derivation, hη.map_algebraMap, hη.pole_pow_mul_deriv_mem, e⟩

theorem lift_compatibility.exi_108 {p : ℕ} {ε' : R'} {δ' : B' → R'} {h_loc_19683 : Fin g → h_arg_11444.filtered_piece_le_homogeneous_image}
    (h : h_arg_11444.lift_compatibility p ε' δ' h_loc_19683) (φ : 𝒟.RootTranslationMorphism h_arg_11444) :
    φ.toRootTranslationMorphism_1.lift_compatibility p ε' (fun b => δ' (φ.onBase b)) h_loc_19683 := by
  obtain ⟨η, hη, e⟩ := h
  refine ⟨fun v => η (φ.ring_hom v), ?_, fun b => ?_,
    fun c v wed_100 => hη.pole_pow_mul_deriv_mem c _ (φ.map_mem_of_mem c v wed_100), fun v b => ?_⟩
  · have := hη.is_frobenius_derivation.comp φ.ring_hom
    rwa [show h_arg_11444.red.comp φ.ring_hom = φ.onFun.comp 𝒟.red from RingHom.ext φ.reduction_commutes] at this
  · simp only [φ.map_algebra_map, hη.map_algebraMap]
  · simpa only [φ.reduction_commutes] using e (φ.ring_hom v) b

theorem RootTranslationMorphism.root_translation_base (φ : 𝒟.RootTranslationMorphism h_arg_11444) (b : B) :
    h_arg_11444.base (φ.onBase b) = φ.map_additive_coeffs (𝒟.base b) :=
  h_arg_11444.injective <| by
    rw [← h_arg_11444.residue_expansion_of_constant, ← φ.map_algebra_map, φ.reduction_commutes, 𝒟.residue_expansion_of_constant,
      φ.on_fun_algebra_map]

structure TranslationTestFamily (𝒟 : ApproximateRootTranslations g n n' ι B S R K) (J L : Type) where
  func : J → 𝒟.exists_polynomial_of_independent_ratios n
  form : L → 𝒟.filtered_piece_le_homogeneous_image →ₗ[R] R

namespace TranslationTestFamily

variable {J L σ A : Type} [CommRing A] {r : ℕ} (μ : 𝒟.TranslationTestFamily J L)

def specialization_at_marked_point (y : R →+* A) (ω : 𝒟.filtered_piece_le_homogeneous_image) : L → A := fun l => y (μ.form l ω)

def principal_minor_matrix (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L) (u : Fin g → L → A) : A :=
  (Matrix.of fun i j : Fin g ⊕ Fin r =>
    Sum.elim u (fun b => μ.specialization_at_marked_point y (𝒟.translation_linear_map (μ.func (β b)))) j (γ i)).det

noncomputable def polynomial [Fintype σ] (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)
    (h_arg_4253 : Fin g → 𝒟.filtered_piece_le_homogeneous_image) (ϖ : σ → Fin g → 𝒟.filtered_piece_le_homogeneous_image) : MvPolynomial σ R :=
  μ.principal_minor_matrix MvPolynomial.C β γ fun a => μ.specialization_at_marked_point MvPolynomial.C (h_arg_4253 a) +
    ∑ s, (MvPolynomial.X s : MvPolynomial σ R) • μ.specialization_at_marked_point MvPolynomial.C (ϖ s a)

def MatrixSplittingConditions [Fintype L] : Prop := ∃ ω : L → 𝒟.filtered_piece_le_homogeneous_image, ∀ η, η = ∑ l, μ.form l η • ω l

def derivation_compatible_at (μ' : h_arg_11444.TranslationTestFamily J L) (φ : 𝒟.RootTranslationMorphism_1 h_arg_11444) (u v : R') : Prop :=
  (∀ j, φ.onFun (μ.func j) = u • (μ'.func j : K')) ∧
    ∀ l ω, φ.map_additive_coeffs (μ.form l ω) = v * μ'.form l (φ.push ω)

theorem map_principal_minor_matrix {A' : Type} [CommRing A'] (ψ : A →+* A') (y : R →+* A) (β : Fin r → J)
    (γ : Fin g ⊕ Fin r → L) (u : Fin g → L → A) :
    ψ (μ.principal_minor_matrix y β γ u) = μ.principal_minor_matrix (ψ.comp y) β γ fun a l => ψ (u a l) := by
  rw [principal_minor_matrix, RingHom.map_det]
  congr 1
  ext i j
  cases j <;> rfl

theorem principal_minor_matrix_substitution [Fintype σ] (y : R →+* A) (t : σ → A) (β : Fin r → J)
    (γ : Fin g ⊕ Fin r → L) (h_arg_4253 : Fin g → 𝒟.filtered_piece_le_homogeneous_image) (ϖ : σ → Fin g → 𝒟.filtered_piece_le_homogeneous_image) :
    MvPolynomial.eval₂ y t (μ.polynomial β γ h_arg_4253 ϖ) =
      μ.principal_minor_matrix y β γ fun a => μ.specialization_at_marked_point y (h_arg_4253 a) + ∑ s, t s • μ.specialization_at_marked_point y (ϖ s a) := by
  rw [← MvPolynomial.coe_eval₂Hom, polynomial, map_principal_minor_matrix, MvPolynomial.eval₂Hom_comp_C]
  congr 1
  ext a l
  simp [specialization_at_marked_point]

end TranslationTestFamily

end ApproximateRootTranslations

structure ScaledCoordinateDerivations (O : Type) {B σ : Type} [CommRing O] [CommRing B] [Algebra O B] [Fintype σ]
    [DecidableEq σ] (f : σ → B) (W : B) where
  part : σ → Derivation O B B
  part_eq_delta : ∀ i j, part i (f j) = if i = j then W else 0
  expand : ∀ b, W • KaehlerDifferential.D O B b = ∑ i, part i b • KaehlerDifferential.D O B (f i)

namespace ScaledCoordinateDerivations

variable {O B R σ : Type} [CommRing O] [CommRing B] [CommRing R] [Algebra O B] [Fintype σ]
  [DecidableEq σ] {f : σ → B} {W : B}

def scaled_derivation_value (p : ℕ) (F : ScaledCoordinateDerivations O f W) (π : B →+* R) (i : σ) (b : B) : R := π (F.part i b) ^ p

def scaled_derivation_value_1 (p : ℕ) (F : ScaledCoordinateDerivations O f W) (π : B →+* R) (δ : B → R) (b : B) : R :=
  π W ^ p * δ b - ∑ i, δ (f i) * F.scaled_derivation_value p π i b

end ScaledCoordinateDerivations

def ApproximateRootTranslations.scaled_translation_derivation (p : ℕ) {g n n' : ℕ} {ι B S R K σ : Type} [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [Fintype σ] [DecidableEq σ]
    (𝒟 : ApproximateRootTranslations g n n' ι B S R K) {f : σ → B} {W : B} (F : ScaledCoordinateDerivations ℤ f W) (δ : B → R)
    (h_arg_4253 : Fin g → 𝒟.filtered_piece_le_homogeneous_image) (ϖ : σ → Fin g → 𝒟.filtered_piece_le_homogeneous_image) : Prop :=
  𝒟.lift_compatibility p (𝒟.base W ^ p) (F.scaled_derivation_value_1 p 𝒟.base δ) h_arg_4253 ∧
    ∀ i, 𝒟.lift_compatibility p 0 (F.scaled_derivation_value p 𝒟.base i) (ϖ i)

end w_arith.AbelianHeights_1.valuation_level_condition
