module

public import P.PrimeBoundFinsetCombination_M81659
public import P.RootWeightOfPositiveForm_M47381

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteConfigurations_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

section
variable [V : Val] {H G polar_bilinear_form NormalizedWeightCoordinates N X : Type} [Fintype H] [Fintype G] [Fintype polar_bilinear_form] [Fintype NormalizedWeightCoordinates]
  [Fintype N]
  {κ σ R l β ld J z lo hi acc D j : ℕ} {T : DifferentialHeightFunctional H G NormalizedWeightCoordinates ((Bool × Fin β) × N) (Fin ld × N)}

lemma use (hV : V.AffineRelationSystem D j (j + 1)) (hd : joint_weight_filtration 1 T.converges_adically) (wed_100 : ∀ v, joint_weight_filtration 1 (T.lift_residue_array v))
    (hF : EncodingSizeBounds H G polar_bilinear_form NormalizedWeightCoordinates ((Bool × Fin β) × N) (Fin ld × N) κ σ R) (ε : polar_bilinear_form × N ≃ modular_matrix_space l) (v₀ : H)
    (i₀ : G)
    (e : FiniteAdditiveEncoding κ H polar_bilinear_form NormalizedWeightCoordinates ((Bool × Fin β) × N) (modular_matrix_space l)) {fl : G → Equiv.Perm H} (hc : LocalSiegelChart fl)
    (hβ : 0 < β)
    {B : FilteredNilpotentGenerators X J z} {I : X → Prop} (hB : B.Spec lo hi acc I)
    {toX : (H × (Bool × Fin β) × N → F) → X}
    (hT : ∀ s (x : polar_bilinear_form → _), T.operator_family_lipschitz_bound fl κ s x = B.exists_eventual_affine_exponent lo hi j κ I (fun b => toX (x b)) s) {π : H → H}
    (hI : ∀ y, I (toX y) ↔ ∀ v t i, y (v, (true, t), i) = y (π v, (false, t), i)) {p : MonomialParameters}
    (h1 : p.e + 2 * card polar_bilinear_form ≤ acc * κ) (h2 : lo * card polar_bilinear_form ≤ p.b) (h3 : p.ζ + lo * card polar_bilinear_form ≤ hi * κ)
    (h4 : 804 * exists_adjoin_coeffs_of_valuation_cover (card polar_bilinear_form) R σ ≤ p.m) :
    ∃ A : dedekind_bound_1.finite_family_index_3 (BoundedLatticePairs l) H G β ld, dedekind_bound_1.monomial_family_condition D j p fl π A ∧
      ∀ s v, auxiliary_coefficient_polynomial ((2 * card G * (2 * β * card H + 1) + 2 * β + 1) * 2 ^ l +
        400404 * exists_adjoin_coeffs_of_valuation_cover (card polar_bilinear_form) R σ) (A s v) := by
  obtain ⟨A, hA, hP⟩ := exists_siegel_chart_product_family ε v₀ i₀ e hd wed_100 hF hc hβ
  refine ⟨A, ?_, hP⟩
  intro x
  have hN : ∀ s, isi_100 D (B.exists_eventual_affine_exponent lo hi j κ I (fun b => toX (prime_bound_finset_combination ε x b)) s) ≤ 2 ^ p.m := fun s => by
    rw [← hT]
    exact ((operator_bound_family hd wed_100 hF fl s (ι := Unit ⊕ polar_bilinear_form × (H × (Bool × Fin β) × N))
      (X := fun a b k => a (.inr (b, k))) fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _).exists_uniform_weight_power_bound hV
      (Sum.elim (fun _ => 0) fun q => prime_bound_finset_combination ε x q.1 q.2)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  convert nilpotent_generator_interval_bound hB h1 h2 h3 _ hN using 1
  · simp only [hI, prime_bound_finset_combination]
    exact ⟨fun h b v t i => by rw [h], fun h v t => funext fun w => by
      obtain ⟨⟨b, i⟩, rfl⟩ := ε.surjective w; exact h b v t i⟩
  · funext s
    exact (hA x s).trans (hT s _)
end

lemma local_siegel_chart_add_right {k d : ℕ} {g : Fin d → modular_matrix_space k} (h : Submodule.span joint_observable_filtration (Set.range g) = ⊤) :
    LocalSiegelChart fun i => Equiv.addRight (g i) := by
  intro Q hQ v v' wed_100
  have key : ∀ a ∈ Submodule.span joint_observable_filtration (Set.range g), ∀ w, Q (w + a) ↔ Q w := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact (hQ · i)
    | zero => simp
    | add x y _ _ hx hy => intro w; rw [← add_assoc, hy, hx]
    | smul c x _ hx =>
      intro w
      rcases (show c = 0 ∨ c = 1 by revert c; decide) with rfl | rfl <;> simp [hx]
  simpa using (key (v' - v) (by simp [h]) v).2 wed_100

@[reducible] def parametrization_of_codim_one (j : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : Val :=
  ⟨a, Unit, fun _ => j, fun _ => φ⟩
lemma codimension_one_base_change_compatible (j : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : (parametrization_of_codim_one j φ).BaseChangeCompatibility j φ :=
  ⟨(), Function.Embedding.refl _, rfl, fun _ => rfl⟩

def parametrization_degree_bound (h d β ld : ℕ) : ℕ := 7 + 2 * β * h + 2 * β + h * d * ld + h
def submodule_size_bound (h d β ld : ℕ) : ℕ := h * (h + 1) + 12 + 2 * β * h + 2 * β + 2 * d * ld + 24 * β * h +
  (2 * d * (2 * β * h + 1) + 2 * β + 1) + 400404 * (4 * (parametrization_degree_bound h d β ld + 2))

lemma valuation_derivation_bound {m n l c : ℕ} (hn : 0 < n) (h : m * n = 2 ^ l) :
    exists_adjoin_coeffs_of_valuation_cover m (c * n) (l + 1) ≤ 4 * (c + 2) * (2 ^ l * eta_100 (2 ^ l)) := by
  rw [exists_adjoin_coeffs_of_valuation_cover, eta_100, Nat.log_pow (by norm_num), ← h]
  calc _ ≤ m * ((c + 2) * n * (l + 1)) * (4 * (l + 1) ^ 2) := by
        gcongr <;> nlinarith [Nat.mul_le_mul (le_refl (c * n)) (Nat.le_add_left 1 l),
          Nat.mul_le_mul (show 1 ≤ n by omega) (le_refl (l + 1))]
    _ = _ := by ring

lemma scaled_error_le_of_pow_le {m c K : ℕ} (hc : 0 < c) (h1 : 3 * c ≤ K) (h2 : K ≤ m) : 2 * m ≤ K * (m / c) := by
  have hq : 3 ≤ m / c := (Nat.le_div_iff_mul_le hc).2 (by nlinarith)
  have hm := Nat.lt_mul_div_succ m hc
  nlinarith [Nat.mul_le_mul_right (m / c) h1, Nat.mul_le_mul_left c hq]

lemma ultrascale_error_bounds {m n κ K C : ℕ} (hK : 0 < K) (hC : 1 ≤ C) (h1 : 2 * m ≤ K * κ) (h2 : 2 * K ≤ n) :
    C * (m * n) / K + 2 * m ≤ C * n * κ := by
  refine Nat.le_of_mul_le_mul_right (c := K) ?_ hK
  have hq := Nat.div_mul_le_self (C * (m * n)) K
  nlinarith [Nat.mul_le_mul_left (C * n) h1, Nat.mul_le_mul_right K h1,
    Nat.mul_le_mul_right (κ * K) h2, Nat.mul_le_mul_right (n * κ * K) hC]
lemma height_lower_bound_matrix_log {m n κ K C' E : ℕ} (hK : 0 < K) (hC : K * E ≤ C') (h1 : 2 * m ≤ K * κ) :
    C' * (m * n) / K + E * n * m ≤ C' * n * κ := by
  refine Nat.le_of_mul_le_mul_right (c := K) ?_ hK
  have hq := Nat.div_mul_le_self (C' * (m * n)) K
  nlinarith [Nat.mul_le_mul_left (C' * n) h1, Nat.mul_le_mul_right (n * m) hC]

lemma division_product_bound {m n c : ℕ} (hn : 20 ≤ n) :
    m * (5 + n / 4) + 2 * (m / (4 * c)) * (c * n) ≤ m * n := by
  have hq := Nat.div_mul_le_self m (4 * c)
  have h5 : 2 * (5 + n / 4) ≤ n := by omega
  nlinarith [Nat.mul_le_mul_left m h5, Nat.mul_le_mul_right n hq]

lemma power_growth_estimate_2 (b : ℕ) : ∃ n₀, ∀ S n, 1 ≤ S → n₀ * S ^ 3 ≤ n →
    (S + b) * n + (3 * (b * n + 1) + 1) ≤ 2 ^ (n / 4) := by
  obtain ⟨b₀, hb₀⟩ := @eventually_pow_le_two_pow Val.aeval_zero_of_universal_vanishing 5 3
  refine ⟨4 * b₀ + 4 * b + 4, fun S n hS hn => ?_⟩
  have h1 : (4 * b₀ + 4 * b + 4) * S ≤ n :=
    le_trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) S)) hn
  have a1 := Nat.mul_le_mul_left (4 * b₀ + 4) hS
  have a2 := Nat.mul_le_mul_left (4 * b) hS
  have h2 : 4 * b₀ + 4 ≤ n := by nlinarith
  have h3 : n ≤ 5 * (n / 4) + 2 := by omega
  have h5 : S + 4 * b ≤ n := by nlinarith
  calc _ = (S + 4 * b) * n + 4 := by ring
    _ ≤ n * n + n * n := by nlinarith [Nat.mul_le_mul_right n h5]
    _ ≤ (5 * (n / 4) + 2) ^ 3 := by
      nlinarith [Nat.mul_le_mul h3 h3,
        Nat.mul_le_mul_right ((5 * (n / 4) + 2) * (5 * (n / 4) + 2))
          (by omega : 2 ≤ 5 * (n / 4) + 2)]
    _ ≤ 2 ^ (n / 4) := hb₀ _ (by omega)

lemma finite_permutation_filtration_bound {Q H G NormalizedWeightCoordinates L Y X : Type} [Fintype Q] [Fintype H] [Fintype G] [Fintype NormalizedWeightCoordinates] [Fintype L]
    [Fintype Y] [Nonempty Q] {J z lo hi acc D a : ℕ} (v₀ : H) {fl : G → Equiv.Perm H}
    {B : Q → FilteredNilpotentGenerators X J z} {I : Q → X → Prop} (hB : ∀ q, (B q).Spec lo hi acc (I q))
    {toX : (H × L → F) → X} (hW : ∀ q j, permutation_statistic_condition Y fl toX ((B q).t j))
    (nm : AnalyticParametrization J z ↪ (NormalizedWeightCoordinates → F)) (h1 : lo ≤ D) (h2 : hi + z ≤ D)
    (ha : card Q * (card H + 1) + (2 * (5 + card NormalizedWeightCoordinates) + (card H + 1) * card L +
      2 * card G * card Y) ≤ a) :
    ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, |(φ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.BaseChangeCompatibility j φ → ∀ q,
      ∃ T : DifferentialHeightFunctional H G NormalizedWeightCoordinates L Y, joint_weight_filtration 1 T.converges_adically ∧ (∀ v, joint_weight_filtration 1 (T.lift_residue_array v)) ∧
        ∀ (polar_bilinear_form : Type) [Fintype polar_bilinear_form] (κ : ℕ) s (x : polar_bilinear_form → _),
        T.operator_family_lipschitz_bound fl κ s x = (B q).exists_eventual_affine_exponent lo hi j κ (I q) (fun b => toX (x b)) s := by
  choose A hA using hW
  obtain ⟨φ, hφ, hT⟩ := exists_finite_sign_parametrization (T := Q × Option H)
    (A := ((BoundedLieFiltration ⊕ NormalizedWeightCoordinates) ⊕ H × L) ⊕ ((BoundedLieFiltration ⊕ NormalizedWeightCoordinates) ⊕ L ⊕ (Bool × G) × Y))
    (fun t w => t.2.elim (root_certificate_type_d lo hi (B t.1) (I t.1) toX nm fun k => w (.inl k))
      fun v => signed_coordinate_weight_2 (B t.1) nm v₀ (A t.1) v fun k => w (.inr k)) (by
      simp
      nlinarith [ha])
  refine ⟨φ, fun v => ?_, fun V j hV q =>
    ⟨signed_function_value lo hi (B q) (I q) toX nm v₀ (A q) j, ?_, fun v => ?_,
    fun polar_bilinear_form _ κ s x => signed_sum_eq lo hi (B q) (I q) toX nm v₀ (A q) fl (hA q) j s x⟩⟩
  · obtain ⟨⟨q, o⟩, u, hu⟩ := hφ v
    rw [hu]
    rcases o with _ | w
    · exact abs_interval_coordinate_le lo hi (B q) (I q) toX nm h1 h2 fun k => u (Sum.inl k)
    refine abs_height_coordinate_le (B q) nm v₀ (A q) (fun j => ?_) w fun k => u (Sum.inr k)
    have := (hB q).1 j
    exact abs_le.2 ⟨by omega, by omega⟩
  · exact joint_weight_filtration_congr ((hT V j hV (q, none)).comp (g := fun u => Sum.elim u 0)
      fun k => by rcases k with k | k; exacts [depends_on_one_coordinate.exists_complex_lattice_realization _, depends_on_one_coordinate.const _]) fun u => rfl
  · exact joint_weight_filtration_congr ((hT V j hV (q, some v)).comp (g := fun u => Sum.elim 0 u)
      fun k => by rcases k with k | k; exacts [depends_on_one_coordinate.const _, depends_on_one_coordinate.exists_complex_lattice_realization _]) fun u => rfl

lemma joint_weight_filtration_estimate_1 [V : Val] {H G X : Type} [Fintype H] [Fintype G] {l β ld J b K C C' n D j : ℕ}
    (hV : V.AffineRelationSystem D j (j + 1)) {T : DifferentialHeightFunctional H G (Fin (n / 4)) ((Bool × Fin β) × Fin n) (Fin ld × Fin n)}
    (hd : joint_weight_filtration 1 T.converges_adically) (wed_100 : ∀ v, joint_weight_filtration 1 (T.lift_residue_array v)) (v₀ : H) (i₀ : G)
    {fl : G → Equiv.Perm H} (hc : LocalSiegelChart fl) (hβ : 0 < β)
    {B : FilteredNilpotentGenerators X J (b * n)} {I : X → Prop} (hB : B.Spec ((C + b) * n) (C' * n) (C * n) I)
    {toX : (H × (Bool × Fin β) × Fin n → F) → X}
    (hT : ∀ (polar_bilinear_form : Type) [Fintype polar_bilinear_form] (κ : ℕ) s (x : polar_bilinear_form → _),
      T.operator_family_lipschitz_bound fl κ s x = B.exists_eventual_affine_exponent ((C + b) * n) (C' * n) j κ I (fun b => toX (x b)) s) {π : H → H}
    (hI : ∀ y, I (toX y) ↔ ∀ v t i, y (v, (true, t), i) = y (π v, (false, t), i))
    (hK : submodule_size_bound (card H) (card G) β ld ≤ K) (hC : 1 ≤ C) (hC' : K * (C + b) ≤ C') (hn : 2 * K ≤ n)
    (hm : n ∣ 2 ^ l)
    (hl : K * n ≤ 2 ^ l) : ∃ A : PolynomialEliminationData.dedekind_bound_1.finite_family_index_3 (BoundedLatticePairs l) H G β ld,
      PolynomialEliminationData.dedekind_bound_1.monomial_family_condition D j
        ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * eta_100 (2 ^ l)⟩ fl π A ∧
        ∀ s v, auxiliary_coefficient_polynomial (K * 2 ^ l * eta_100 (2 ^ l)) (A s v) := by
  obtain ⟨m, hm'⟩ := hm
  have hmn : m * n = 2 ^ l := by rw [hm', mul_comm]
  unfold submodule_size_bound at hK
  have hK0 : 0 < K := by omega
  have form_nonneg_of_mem : 0 < n := by omega
  have h_le_6180 : K ≤ m := Nat.le_of_mul_le_mul_right (hmn ▸ hl) form_nonneg_of_mem
  have hH : 0 < card H := Fintype.card_pos_iff.2 ⟨v₀⟩
  have hlo_110 : 0 < 4 * (card H * (2 * β)) := by positivity
  have hκ := scaled_error_le_of_pow_le hlo_110 (K := K)
    (by rw [show 3 * (4 * (card H * (2 * β))) = 24 * β * card H by ring]; omega) h_le_6180
  have hu := valuation_derivation_bound (c := parametrization_degree_bound (card H) (card G) β ld) form_nonneg_of_mem hmn
  have h_loc_3173 : 2 ^ l ≤ 2 ^ l * eta_100 (2 ^ l) := Nat.le_mul_of_pos_right _ (by unfold eta_100; positivity)
  let ε : Fin m × Fin n ≃ modular_matrix_space l := Fintype.equivOfCardEq (by simpa using hmn)
  obtain ⟨e⟩ : Nonempty (FiniteAdditiveEncoding (m / (4 * (card H * (2 * β)))) H (Fin m) (Fin (n / 4))
      ((Bool × Fin β) × Fin n) (modular_matrix_space l)) := Function.Embedding.nonempty_of_card_le (by
    simpa [hmn, mul_assoc] using division_product_bound (m := m) (n := n) (c := card H * (2 * β)) (by omega))
  have hF : EncodingSizeBounds H G (Fin m) (Fin (n / 4)) ((Bool × Fin β) × Fin n) (Fin ld × Fin n)
      (m / (4 * (card H * (2 * β)))) (l + 1) (parametrization_degree_bound (card H) (card G) β ld * n) := by
    refine ⟨by simp; omega, ?_, ?_, ?_⟩
    · rw [Fintype.card_fin]
      exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.mul_div_le m _)
    · rw [Fintype.card_fin, pow_succ', ← hmn]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ form_nonneg_of_mem)
    · have := Nat.le_mul_of_pos_right (card H) form_nonneg_of_mem
      have := Nat.div_le_self n 4
      simp [parametrization_degree_bound]
      nlinarith
  have hs := Nat.mul_le_mul_right (2 ^ l * eta_100 (2 ^ l))
    ((Nat.add_le_add_right (Nat.le_add_left _ _) _).trans hK)
  have hs' := Nat.mul_le_mul_left (2 * card G * (2 * β * card H + 1) + 2 * β + 1) h_loc_3173
  rw [add_mul, mul_assoc 400404, ← mul_assoc K] at hs
  obtain ⟨A, hA, hP⟩ := use hV hd wed_100 hF ε v₀ i₀ e hc hβ hB (hT _ _) hI
    (p := ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * eta_100 (2 ^ l)⟩)
    (by simpa [← hmn] using ultrascale_error_bounds hK0 hC hκ hn)
    (le_of_eq (by simp only [← hmn, Fintype.card_fin]; ring))
    (by simpa [← hmn] using height_lower_bound_matrix_log (n := n) hK0 hC' hκ) (by simp only [Fintype.card_fin]; omega)
  exact ⟨A, hA, fun s v => growth_le_of_power_bound (hP s v) (by rw [Fintype.card_fin]; omega)⟩

theorem modular_matrix_permutation_bound {k d β ld b K C C' n J : ℕ} {g : Fin d → modular_matrix_space k} (hd : 0 < d) (hβ : 0 < β)
    (hg : Submodule.span joint_observable_filtration (Set.range g) = ⊤) {dec : ∀ (π : Equiv.Perm (modular_matrix_space k)), DecidablePred
      fun x : modular_matrix_space k → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) => ∀ v, (x v).2 = (x (π v)).1}
    {ite_101 : DecidableEq (modular_matrix_space k)} {ite_102 : Fintype (modular_matrix_space k × Fin d)} {fou_104 : DecidableEq (modular_matrix_space k × Fin d)}
    (h : ∀ π : Equiv.Perm (modular_matrix_space k),
      BoundedIntegralPolynomialData (fun x => @ite _ (∀ v, (x v).2 = (x (π v)).1) (dec π x) 1 0)
      (@marked_label_condition_1 _ (modular_matrix_space k × Fin d) Pi.instFintype ite_101 ite_102 fou_104 _ (fun p c => cond c (p.1 + g p.2) p.1)
        fun _ => ld * n)
      J ((C + b) * n) (C' * n) (C * n) (b * n))
    (hK : submodule_size_bound (2 ^ k) d β ld ≤ K) (hC : 1 ≤ C) (hC' : K * (C + b) ≤ C') (hn : 2 * K ≤ n)
    (blo_104 : J + (3 * (b * n + 1) + 1) ≤ 2 ^ (n / 4)) :
    ∃ φ : (Fin (K * n) → F) → SignType × ℤ, (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧
      ∀ (V : Val) (D j l : ℕ), V.BaseChangeCompatibility j φ → (C + C' + b) * n ≤ D → n ∣ 2 ^ l → K * n ≤ 2 ^ l →
        ∀ q : modular_matrix_space k,
        ∃ A : PolynomialEliminationData.dedekind_bound_1.finite_family_index_3 (BoundedLatticePairs l) (modular_matrix_space k) (Fin d) β ld,
          PolynomialEliminationData.dedekind_bound_1.monomial_family_condition D j
            ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * eta_100 (2 ^ l)⟩
            (fun i => Equiv.addRight (g i)) (· + q) A ∧ ∀ s v, auxiliary_coefficient_polynomial (K * 2 ^ l * eta_100 (2 ^ l)) (A s v) ∧
          ∀ a, LieSupportProjector j (j + 1) (A s v a) ∧ isi_100 D (A s v a) ≤ 2 ^ (2 * (K * 2 ^ l * eta_100 (2 ^ l))) := by
  rw [show (Pi.instFintype : Fintype (modular_matrix_space k)) = h_arg_10724 from Subsingleton.elim _ _] at h
  choose B hBg hB using fun q : modular_matrix_space k =>
    exists_prime_window_generators (h (.addRight q)) (le_of_eq (add_mul ..))
  obtain ⟨e⟩ : Nonempty ((Fin β × Fin n → F) ≃ Fin (2 ^ (β * n))) :=
    ⟨Fintype.equivFinOfCardEq (by simp)⟩
  obtain ⟨norm_bound_of_generated_degree, hV2⟩ : ∃ norm_bound_of_generated_degree : ((Bool × Fin β) × Fin n → F) → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)),
      ∀ y y', (norm_bound_of_generated_degree y).2 = (norm_bound_of_generated_degree y').1 ↔ ∀ t i, y ((true, t), i) = y' ((false, t), i) :=
    ⟨fun y => (e fun p => y ((false, p.1), p.2), e fun p => y ((true, p.1), p.2)), fun y y' => by
      simp only [e.apply_eq_iff_eq, funext_iff, Prod.forall]⟩
  obtain ⟨nm⟩ : Nonempty (AnalyticParametrization J (b * n) ↪ (Fin (n / 4) → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [add_assoc] using blo_104)
  have hn1 : 1 ≤ n := by unfold submodule_size_bound at hK; omega
  have h_ne_zero_472 := (Nat.mul_le_mul_right n (show 2 ^ k * (2 ^ k + 1) + 12 + 2 * β * 2 ^ k + 2 * β +
    2 * d * ld ≤ submodule_size_bound (2 ^ k) d β ld by unfold submodule_size_bound; omega)).trans (Nat.mul_le_mul_right n hK)
  obtain ⟨φ, hφ, h_loc_9550⟩ := finite_permutation_filtration_bound (D := (C + C' + b) * n) (a := K * n) 0 hB
    (fun q j => constant_family_iteration (Y := Fin ld × Fin n) (fl := fun i => Equiv.addRight (g i)) (hBg q j)
      (by simp) norm_bound_of_generated_degree) nm (by nlinarith) (by nlinarith) (by
      simp
      nlinarith [Nat.div_le_self n 4, Nat.mul_le_mul_left (2 ^ k * (2 ^ k + 1)) hn1])
  refine ⟨φ, hφ, fun V D j l hV hD hm hl q => ?_⟩
  have hS : (parametrization_of_codim_one j φ).AffineRelationSystem D j (j + 1) :=
    fun _ => ⟨le_rfl, j.lt_succ_self, fun v => (hφ v).trans (by exact_mod_cast hD)⟩
  obtain ⟨T, hd', hv', h_exists_73⟩ := h_loc_9550 _ j (codimension_one_base_change_compatible j φ) q
  obtain ⟨A, hA, hP⟩ := joint_weight_filtration_estimate_1 (V := parametrization_of_codim_one j φ) hS hd' hv' 0 ⟨0, hd⟩ (local_siegel_chart_add_right hg) hβ (hB q)
    (toX := fun y v => norm_bound_of_generated_degree fun l => y (v, l)) h_exists_73 (π := (· + q))
    (fun y => forall_congr' fun v => hV2 _ _) (by simpa using hK) hC hC' hn hm hl
  exact ⟨A, hA, fun s v => ⟨joint_weight_filtration.lift' (V := parametrization_of_codim_one j φ) (fun _ => hV) (hP s v), fun a =>
    ⟨joint_weight_filtration.f670928 (V := parametrization_of_codim_one j φ) (hP s v) hS fun p => a p.1 p.2,
      joint_weight_filtration.exists_uniform_weight_power_bound (V := parametrization_of_codim_one j φ) (hP s v) hS fun p => a p.1 p.2⟩⟩⟩

end
end Ari_102.PolynomialEliminationData.FiniteConfigurations_1
