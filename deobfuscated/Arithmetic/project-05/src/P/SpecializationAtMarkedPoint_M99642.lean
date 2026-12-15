module
public import P.RowDependenceOrExistsInvertibleMinor_M94473
public import P.OrbitSeparationIdentity_M98062
public import P.LogarithmicDerivativeExpansion_M49180

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_condition_17
open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1

variable (S : SmoothHomogeneousPresentation) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

def thr_101 (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2) : gen (theta_coordinate_products θ lam y) :=
  exi_109 S θ lam y j l / exi_109 S θ lam y j b + ((ε : ℕ) : gen (theta_coordinate_products θ lam y))

theorem theta_ratio_eval_mem_gen (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (j : Fin N) (b : Fin (S.r + 1)) (i : Fin p)
    (l : Fin (S.r + 1)) :
    ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m) / y (j, b)) (S.ω.c a b l) ∈
      gen (theta_coordinate_products θ lam y) :=
  sum_mem fun a _ => mul_mem (scalar_mem_theta_gen S θ lam y _)
    (integer_integrality_condition_2.aeval_mem_of_integral_coeffs (gen (theta_coordinate_products θ lam y)).toSubalgebra (algebra_map_mem_of_abs_le_one S θ lam y hθ)
      (fun m => (div_mem (mem_subring_of_initial_coeffs S θ lam y _) (mem_subring_of_initial_coeffs S θ lam y _) : _ ∈ gen (theta_coordinate_products θ lam y))) _)

def theta_product_generator_2 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (j : Fin N) (b : Fin (S.r + 1)) (i : Fin p)
    (l : Fin (S.r + 1)) : gen (theta_coordinate_products θ lam y) :=
  ⟨_, theta_ratio_eval_mem_gen S θ lam y hθ j b i l⟩

def theta_product_generator (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) : gen (theta_coordinate_products θ lam y) :=
  ⟨algebraMap S.k C θ, algebra_map_mem_of_abs_le_one S θ lam y hθ θ⟩

def theta_product_generator_1 (ia : Fin p × Fin S.ω.g) : gen (theta_coordinate_products θ lam y) :=
  ⟨algebraMap S.E C (lam ia), scalar_mem_theta_gen S θ lam y ia⟩

open Classical in
def derivation_minor_term : Finset (gen (theta_coordinate_products θ lam y)) :=
  Finset.univ.image fun q : Fin N × Fin (S.r + 1) × Fin (S.r + 1) × Fin 2 => thr_101 S θ lam y q.1 q.2.1 q.2.2.1 q.2.2.2

def derivation_divergence {d : ℕ}
    (aev_100 : Basis (Fin d) (gen (theta_coordinate_products θ lam y)) (Derivation ℚ (gen (theta_coordinate_products θ lam y)) (gen (theta_coordinate_products θ lam y))))
    (u : Fin d → gen (theta_coordinate_products θ lam y)) : gen (theta_coordinate_products θ lam y) :=
  (pair_of_derivation_basis (theta_coordinate_products θ lam y) aev_100).der_117 u

open Classical in
def frames {d : ℕ} (aev_100 : Basis (Fin d) (gen (theta_coordinate_products θ lam y)) (Derivation ℚ (gen (theta_coordinate_products θ lam y)) (gen (theta_coordinate_products θ lam y)))) :
    Finset (Fin d → gen (theta_coordinate_products θ lam y)) :=
  (Fintype.piFinset fun _ => derivation_minor_term S θ lam y).filter fun β => (pair_of_derivation_basis (theta_coordinate_products θ lam y) aev_100).der_117 β ≠ 0

open Classical in
def specialization_at_marked_point (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (aev_100 : Basis (Fin d) (gen (theta_coordinate_products θ lam y)) (Derivation ℚ (gen (theta_coordinate_products θ lam y)) (gen (theta_coordinate_products θ lam y)))) :
    Finset (gen (theta_coordinate_products θ lam y)) :=
  derivation_minor_term S θ lam y ∪
    (Finset.univ.image fun q : Fin N × Fin (S.r + 1) × Fin p × Fin (S.r + 1) =>
      theta_product_generator_2 S θ lam y hθ q.1 q.2.1 q.2.2.1 q.2.2.2) ∪
    (Finset.univ.image fun j => ((n j : gen (theta_coordinate_products θ lam y)))⁻¹) ∪ {theta_product_generator S θ lam y hθ} ∪
    (Finset.univ.image (theta_product_generator_1 S θ lam y)) ∪
    (frames S θ lam y aev_100).image (pair_of_derivation_basis (theta_coordinate_products θ lam y) aev_100).der_117

def theta_point_coordinates {F : Type} [Field F] (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (z : FieldValuedPoint (gen (theta_coordinate_products θ lam y)) F) :
    Option (Fin p × Fin S.ω.g) → F :=
  fun q => q.elim (z.val (theta_product_generator S θ lam y hθ)) fun ia => z.val (theta_product_generator_1 S θ lam y ia)

def tuple_max_one_pow_prod {F κ : Type} [Fintype κ] (f : F → ℝ) (g : ℕ) (t : κ → F) : ℝ := ∏ q, max 1 (f (t q)) ^ g

theorem exists_projective_differential_coordinates (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (w : Derivation S.E C C → Fin p → C)
    (hy : ∀ j, 0 < n j ∧ S.ω.projective_chart_condition_1 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value_1 b (o j) (fun l => y (j, l)) D = n j • w D i)
    (j₀ : Fin N) {d : ℕ}
    (aev_100 : Basis (Fin d) (gen (theta_coordinate_products θ lam y)) (Derivation ℚ (gen (theta_coordinate_products θ lam y)) (gen (theta_coordinate_products θ lam y))))
    (J : Fin d → Fin p) (j : Fin N) (b : Fin (S.r + 1)) (hb : y (j, b) ≠ 0) (ε : Fin (S.r + 1) → Fin 2)
    (hε0 : ∀ l ∈ S.ω.Λ b, ε l = 0) (hε : ∀ l ∉ S.ω.Λ b, thr_101 S θ lam y j b l (ε l) ≠ 0) :
    row_100 S θ lam y hθ n o j₀ aev_100 J = ((n j : gen (theta_coordinate_products θ lam y))⁻¹) ^ d *
      ∑ τ : Fin d → Fin (S.r + 1), (∏ i, theta_product_generator_2 S θ lam y hθ j b (J i) (τ i) *
        (if τ i ∈ S.ω.Λ b then 1 else thr_101 S θ lam y j b (τ i) (ε (τ i)))) *
        derivation_divergence S θ lam y aev_100 fun i => thr_101 S θ lam y j b (τ i) (ε (τ i)) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hE : ∀ e : S.E, IsAlgebraic ℚ (algebraMap S.E C e) := fun e =>
    (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  let h : Fin p → Derivation ℚ (gen (theta_coordinate_products θ lam y)) (gen (theta_coordinate_products θ lam y)) → gen (theta_coordinate_products θ lam y) :=
    fun i D => ∑ l, coeff S θ lam y hθ n o j₀ i l * D (exi_109 S θ lam y j₀ l)
  have form_nonneg_of_mem : (n j₀ : C) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
  have h_loc_7383 : ∀ (Δ : Derivation S.E C C) (D : Derivation ℚ (gen (theta_coordinate_products θ lam y)) (gen (theta_coordinate_products θ lam y))),
      (∀ t : gen (theta_coordinate_products θ lam y), Δ (t : C) = (D t : C)) → ∀ i, w Δ i = (h i D : C) := by
    intro Δ D hΔ i
    have h1 := (hy j₀).2.2 Δ i
    rw [nsmul_eq_mul] at h1
    have h2 : w Δ i = (n j₀ : C)⁻¹ * ∑ a, lam (i, a) • S.ω.value_1 a (o j₀) (fun l => y (j₀, l)) Δ := by
      rw [h1, inv_mul_cancel_left₀ form_nonneg_of_mem]
    rw [h2]
    simp only [h, IntermediateField.coe_sum, IntermediateField.coe_mul, ← hΔ]
    simp only [coeff, chart_coordinate_entry, exi_109, HomogeneousCoefficientSystem.value_1, Algebra.smul_def, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  have hx : ∀ l, y (j, l) / y (j, b) ∈ gen (theta_coordinate_products θ lam y) := fun l =>
    div_mem (mem_subring_of_initial_coeffs S θ lam y _) (mem_subring_of_initial_coeffs S θ lam y _)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ l, (⟨_, hx l⟩ : gen (theta_coordinate_products θ lam y)) = exi_109 S θ lam y j l / exi_109 S θ lam y j b := fun l =>
    Subtype.ext (by simp [exi_109])
  let ℓ : Fin (S.r + 1) → gen (theta_coordinate_products θ lam y) := fun l => thr_101 S θ lam y j b l (ε l)
  let h_loc_2641 : Fin p → Fin (S.r + 1) → gen (theta_coordinate_products θ lam y) := fun i l =>
    theta_product_generator_2 S θ lam y hθ j b i l * (if l ∈ S.ω.Λ b then 1 else ℓ l)
  have hK : ∀ i D, h i D = (n j : gen (theta_coordinate_products θ lam y))⁻¹ * ∑ l, theta_product_generator_2 S θ lam y hθ j b i l *
      (if l ∈ S.ω.Λ b then D ⟨_, hx l⟩ / ⟨_, hx l⟩ else D ⟨_, hx l⟩) := by
    intro i D
    apply Subtype.val_injective
    rw [valuation_approximation_property_1.orbit_separation_identity S.homogeneous S.ω n o y (fun i a => lam (i, a)) w hy
      (gen (theta_coordinate_products θ lam y)) hE h h_loc_7383 j b hb hx D i]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> push_cast <;> rfl
  have h_loc_5629 : ∀ i (D : Derivation ℚ (gen (theta_coordinate_products θ lam y)) (gen (theta_coordinate_products θ lam y))) l,
      h_loc_2641 i l * (D (ℓ l) / ℓ l) = theta_product_generator_2 S θ lam y hθ j b i l *
        (if l ∈ S.ω.Λ b then D ⟨_, hx l⟩ / ⟨_, hx l⟩ else D ⟨_, hx l⟩) := by
    intro i D l
    by_cases hl : l ∈ S.ω.Λ b
    · have h0 : ℓ l = ⟨_, hx l⟩ := by simp [ℓ, thr_101, hε0 l hl, exists_ad_nilpotent_eigenvector_of_row_pairings]
      simp only [h_loc_2641, hl, if_true, mul_one, h0]
    · have hD : D (ℓ l) = D ⟨_, hx l⟩ := by simp [ℓ, thr_101, exists_ad_nilpotent_eigenvector_of_row_pairings]
      simp only [h_loc_2641, hl, if_false]
      rw [hD, mul_assoc, mul_div_cancel₀ _ (hε l hl)]
  have hh : ∀ i D, h i D = (n j : gen (theta_coordinate_products θ lam y))⁻¹ * ∑ l, h_loc_2641 i l * (D (ℓ l) / ℓ l) := fun i D => by
    rw [hK]; exact congrArg _ (Finset.sum_congr rfl fun l _ => (h_loc_5629 i D l).symm)
  exact valuation_approximation_property_1.logarithmic_derivative_expansion aev_100 h _ h_loc_2641 ℓ hh J

end Corollaries_1.LogCotangent_1.number_field_valuation_condition_17
