import P.FinrankAdjoinLeCardOfGaloisLabels_M95596

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.scalar_extension_condition_1
open MvPolynomial

variable {σ L : Type} [Field L]

theorem mem_ic_iff_valuation_subrings {s : Set L} {a : L} : a ∈ IC s ↔ ∀ O : ValuationSubring L, (∀ x ∈ s, x ∈ O) → a ∈ O := by
  rw [IC, ← iInf_valuationSubring_superset, Subring.mem_iInf]
  exact ⟨fun h O hO => h ⟨O, hO⟩, fun h O => h O.1 O.2⟩

theorem mem_integral_closure_range_iff {R : Type} [CommRing R] (j : R →+* L) {a : L} :
    a ∈ IC (Set.range j) ↔ j.IsIntegralElem a := by
  have e : Subring.closure (Set.range j) = j.range := by rw [← RingHom.coe_range, Subring.closure_eq]
  unfold IC; rw [e]
  have hc : (algebraMap j.range L).comp j.rangeRestrict = j := rfl
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨q, hq, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := j.rangeRestrict)
      ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective _ j.rangeRestrict_surjective p)) hp
    refine ⟨q, hm, ?_⟩
    rw [← hq, Polynomial.eval₂_map, hc] at h
    exact h
  · rintro ⟨p, hp, h⟩
    exact ⟨p.map j.rangeRestrict, hp.map _, by rw [Polynomial.eval₂_map, hc]; exact h⟩

theorem is_integral_adjoin_iff_monic_eval_eq_zero {R : Type} [CommRing R] (j : R →+* L) {a : L} :
    j.IsIntegralElem a ↔ ∀ O : ValuationSubring L, (∀ x, j x ∈ O) → a ∈ O := by
  rw [← mem_integral_closure_range_iff, mem_ic_iff_valuation_subrings]; simp only [Set.forall_mem_range]

theorem mem_valuation_intersection_iff {T : σ → L} {a : L} : a ∈ mem_valuation_subring_of_over T ↔ ∀ O : ValuationSubring L, (∀ i, T i ∈ O) → a ∈ O := by
  rw [mem_valuation_subring_of_over, mem_ic_iff_valuation_subrings]; simp only [Set.forall_mem_range]

theorem mem_iff_forall_valuation_subrings {T : σ → L} {a : L} :
    a ∈ divisor_section_space_1 T ↔ ∀ O : ValuationSubring L, (∀ i, T i ∈ O) → (∀ q : ℚ, (q : L) ∈ O) → a ∈ O := by
  rw [divisor_section_space_1, mem_ic_iff_valuation_subrings]
  refine forall_congr' fun O => ⟨fun h h1 h2 => h ?_, fun h h1 => h (fun i => h1 _ (.inl ⟨i, rfl⟩)) fun q => h1 _ (.inr ⟨q, rfl⟩)⟩
  rintro x (⟨i, rfl⟩ | ⟨q, rfl⟩)
  exacts [h1 i, h2 q]

theorem mem_field_of_mem_valuation_set {T : σ → L} {a : L} (h : a ∈ mem_valuation_subring_of_over T) : a ∈ divisor_section_space_1 T := mem_iff_forall_valuation_subrings.2 fun O h1 _ => mem_valuation_intersection_iff.1 h O h1
theorem generator_mem_1 (T : σ → L) (i : σ) : T i ∈ mem_valuation_subring_of_over T := mem_valuation_intersection_iff.2 fun _ h => h i
theorem coordinate_mem_generated (T : σ → L) (i : σ) : T i ∈ divisor_section_space_1 T := mem_field_of_mem_valuation_set (generator_mem_1 T i)
theorem rat_cast_mem (T : σ → L) (q : ℚ) : (q : L) ∈ divisor_section_space_1 T := mem_iff_forall_valuation_subrings.2 fun _ _ h => h q

theorem aeval_mem_of_integral_coeffs {S : Type} [SetLike S L] [SubringClass S L] (A : S) {x : σ → L} (hx : ∀ i, x i ∈ A)
    (f : MvPolynomial σ ℤ) : aeval x f ∈ A := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem A a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hx i)

@[simp] theorem eval_int_eq_aeval (T : σ → L) (f : MvPolynomial σ ℤ) : eval_int_mv_polynomial T f = aeval T f := rfl

theorem mem_iff_is_integral {T : σ → L} {a : L} : a ∈ mem_valuation_subring_of_over T ↔ (eval_int_mv_polynomial T).IsIntegralElem a := by
  rw [mem_valuation_intersection_iff, is_integral_adjoin_iff_monic_eval_eq_zero]
  exact forall_congr' fun O => ⟨fun h h1 => h fun i => by simpa using h1 (X i), fun h h1 => h fun f => aeval_mem_of_integral_coeffs O h1 f⟩

theorem root_mem_valuation_subring_of_monic (O : ValuationSubring L) {p : Polynomial L} (hp : p.Monic) (hc : ∀ k, p.coeff k ∈ O) {a : L}
    (h : p.eval a = 0) : a ∈ O := by
  have : O.subtype.IsIntegralElem a := by
    obtain ⟨q, hq, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := O.subtype)
      ((Polynomial.lifts_iff_coeff_lifts p).2 fun k => ⟨⟨_, hc k⟩, rfl⟩) hp
    exact ⟨q, hm, by rw [← Polynomial.eval_map, hq, h]⟩
  exact (is_integral_adjoin_iff_monic_eval_eq_zero _).1 this O fun x => x.2

theorem mem_integral_closure_of_monic_root {s : Set L} {p : Polynomial L} (hp : p.Monic) (hc : ∀ k, p.coeff k ∈ IC s) {a : L}
    (h : p.eval a = 0) : a ∈ IC s :=
  mem_ic_iff_valuation_subrings.2 fun O hO => root_mem_valuation_subring_of_monic O hp (fun k => mem_ic_iff_valuation_subrings.1 (hc k) O hO) h

theorem map_mem_valuation_subring_of_fixing_family {T : σ → L} (g : L →+* L) (hg : ∀ i, g (T i) = T i) {a : L} (h : a ∈ mem_valuation_subring_of_over T) : g a ∈ mem_valuation_subring_of_over T :=
  mem_valuation_intersection_iff.2 fun O h1 => ValuationSubring.mem_comap.1 <| mem_valuation_intersection_iff.1 h (O.comap g) fun i =>
    ValuationSubring.mem_comap.2 (by rw [hg]; exact h1 i)

theorem map_mem_divisor_section_space {T : σ → L} (g : L →+* L) (hg : ∀ i, g (T i) = T i) {a : L} (h : a ∈ divisor_section_space_1 T) : g a ∈ divisor_section_space_1 T :=
  mem_iff_forall_valuation_subrings.2 fun O h1 h2 => ValuationSubring.mem_comap.1 <| mem_iff_forall_valuation_subrings.1 h (O.comap g)
    (fun i => ValuationSubring.mem_comap.2 (by rw [hg]; exact h1 i))
    fun q => ValuationSubring.mem_comap.2 (by rw [map_ratCast]; exact h2 q)

section val
variable {F : Type} [Field F] {A : Subring L} (φ : A →+* F) {a b : L}
theorem val_of_cross_mul (h : a ∈ A) : val φ a = φ ⟨a, h⟩ := dif_pos h
@[simp] theorem val_eq_hom (x : A) : val φ (x : L) = φ x := dif_pos x.2
theorem has_value_at_add (ha : a ∈ A) (hb : b ∈ A) : val φ (a + b) = val φ a + val φ b := by
  rw [val_of_cross_mul φ ha, val_of_cross_mul φ hb, ← map_add]; exact val_of_cross_mul φ (add_mem ha hb)
theorem residue_congr_mul (ha : a ∈ A) (hb : b ∈ A) : val φ (a * b) = val φ a * val φ b := by
  rw [val_of_cross_mul φ ha, val_of_cross_mul φ hb, ← map_mul]; exact val_of_cross_mul φ (mul_mem ha hb)
theorem val_sub_1 (ha : a ∈ A) (hb : b ∈ A) : val φ (a - b) = val φ a - val φ b := by
  rw [val_of_cross_mul φ ha, val_of_cross_mul φ hb, ← map_sub]; exact val_of_cross_mul φ (sub_mem ha hb)
theorem val_flip_signs (ha : a ∈ A) : val φ (-a) = -val φ a := by
  rw [val_of_cross_mul φ ha, ← map_neg]; exact val_of_cross_mul φ (neg_mem ha)
theorem valuation_bound_of_curve_expansion (ha : a ∈ A) (n : ℕ) : val φ (a ^ n) = val φ a ^ n := by
  rw [val_of_cross_mul φ ha, ← map_pow]; exact val_of_cross_mul φ (pow_mem ha n)
@[simp] theorem place_val_zero : val φ 0 = 0 := by rw [← map_zero φ]; exact val_of_cross_mul φ (zero_mem A)
@[simp] theorem val_100 : val φ 1 = 1 := by rw [← map_one φ]; exact val_of_cross_mul φ (one_mem A)
@[simp] theorem val_int_cast (n : ℤ) : val φ (n : L) = n := by
  rw [← map_intCast φ n]; exact val_of_cross_mul φ (intCast_mem A n)
@[simp] theorem val_nat_cast (n : ℕ) : val φ (n : L) = n := by
  rw [← map_natCast φ n]; exact val_of_cross_mul φ (natCast_mem A n)
theorem place_val_linear_combination {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, f i ∈ A) :
    val φ (∑ i ∈ s, f i) = ∑ i ∈ s, val φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h' : ∀ k ∈ s, f k ∈ A := fun k hk => h k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, has_value_at_add φ (h i (Finset.mem_insert_self _ _)) (sum_mem h'), ih h']
theorem has_value_at_prod {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, f i ∈ A) :
    val φ (∏ i ∈ s, f i) = ∏ i ∈ s, val φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h' : ∀ k ∈ s, f k ∈ A := fun k hk => h k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, residue_congr_mul φ (h i (Finset.mem_insert_self _ _)) (prod_mem h'), ih h']
theorem place_aeval {x : σ → L} (hx : ∀ i, x i ∈ A) (f : MvPolynomial σ ℤ) :
    val φ (aeval x f) = aeval (fun i => val φ (x i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, has_value_at_add φ (aeval_mem_of_integral_coeffs A hx p) (aeval_mem_of_integral_coeffs A hx q), hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, aeval_X, aeval_X, residue_congr_mul φ (aeval_mem_of_integral_coeffs A hx p) (hx i), hp]
end val

theorem normalized_inverse_mono {x B B' ρ : ℝ} {D D' : ℕ} (h0 : 0 ≤ x) (h : x ≤ B * ρ ^ D) (hρ : 1 ≤ ρ) (hD : D ≤ D') (hB : B ≤ B') :
    x ≤ B' * ρ ^ D' := by
  have hp : 0 < ρ ^ D := pow_pos (by linarith) D
  have hB0 : 0 ≤ B := by
    by_contra hn
    have := mul_neg_of_neg_of_pos (not_le.1 hn) hp
    linarith
  exact h.trans (mul_le_mul hB (pow_le_pow_right₀ hρ hD) hp.le (hB0.trans hB))

theorem normalized_inverse_data_mul_2 {x y : ℂ} {B B' ρ : ℝ} {D D' : ℕ} (h : ‖x‖ ≤ B * ρ ^ D) (h' : ‖y‖ ≤ B' * ρ ^ D') :
    ‖x * y‖ ≤ B * B' * ρ ^ (D + D') := by
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul h h' (norm_nonneg _) ((norm_nonneg _).trans h)

namespace ClosedProjectiveEmbedding
variable {f g : MvPolynomial σ ℤ} {D D' : ℕ} {B B' : ℝ}
theorem mono (h : ClosedProjectiveEmbedding f D B) (hD : D ≤ D') (hB : B ≤ B') : ClosedProjectiveEmbedding f D' B' :=
  fun t ρ h1 h2 => normalized_inverse_mono (norm_nonneg _) (h t ρ h1 h2) h1 hD hB
theorem nonneg_of_invariant_approximation (h : ClosedProjectiveEmbedding f D B) : 0 ≤ B := by
  have := (norm_nonneg _).trans (h 0 1 le_rfl (by simp)); simpa using this
theorem add (h : ClosedProjectiveEmbedding f D B) (h' : ClosedProjectiveEmbedding g D B') : ClosedProjectiveEmbedding (f + g) D (B + B') := fun t ρ h1 h2 => by
  rw [map_add, add_mul]; exact (norm_add_le _ _).trans (add_le_add (h t ρ h1 h2) (h' t ρ h1 h2))
theorem fg_adjoin_and_is_transcendence_basis (h : ClosedProjectiveEmbedding f D B) (h' : ClosedProjectiveEmbedding g D B') : ClosedProjectiveEmbedding (f - g) D (B + B') := fun t ρ h1 h2 => by
  rw [map_sub, add_mul]; exact (norm_sub_le _ _).trans (add_le_add (h t ρ h1 h2) (h' t ρ h1 h2))
theorem mul (h : ClosedProjectiveEmbedding f D B) (h' : ClosedProjectiveEmbedding g D' B') : ClosedProjectiveEmbedding (f * g) (D + D') (B * B') := fun t ρ h1 h2 => by
  rw [map_mul]; exact normalized_inverse_data_mul_2 (h t ρ h1 h2) (h' t ρ h1 h2)
theorem X (i : σ) : ClosedProjectiveEmbedding (X i) 1 1 := fun t ρ _ h2 => by simpa using h2 i
theorem C (n : ℤ) : ClosedProjectiveEmbedding (C n : MvPolynomial σ ℤ) 0 |(n : ℝ)| := fun t ρ _ _ => by simp
theorem tendsto_of_flat_valuation_transfer : ClosedProjectiveEmbedding (1 : MvPolynomial σ ℤ) 0 1 := fun t ρ _ _ => by simp
theorem pow (h : ClosedProjectiveEmbedding f D B) (n : ℕ) : ClosedProjectiveEmbedding (f ^ n) (n * D) (B ^ n) := by
  induction n with
  | zero => simpa using tendsto_of_flat_valuation_transfer
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact ih.mul h
theorem pol_100 {ι : Type} (s : Finset ι) {f : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ s, ClosedProjectiveEmbedding (f i) D B) :
    ClosedProjectiveEmbedding (∑ i ∈ s, f i) D (s.card * B) := fun t ρ h1 h2 => by
  rw [map_sum, mul_assoc, ← nsmul_eq_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i hi => h i hi t ρ h1 h2)
theorem comp {τ : Type} {x : σ → MvPolynomial τ ℤ} {E : ℕ} {W : ℝ} (h : ClosedProjectiveEmbedding f D B) (hW : 1 ≤ W)
    (hx : ∀ i, ClosedProjectiveEmbedding (x i) E W) : ClosedProjectiveEmbedding (aeval x f) (E * D) (B * W ^ D) := fun t ρ h1 h2 => by
  have := h (fun i => aeval t (x i)) (W * ρ ^ E) (one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ h1))
    fun i => hx i t ρ h1 h2
  rw [mul_pow, ← pow_mul, ← mul_assoc, ← comp_aeval_apply] at this
  exact this
end ClosedProjectiveEmbedding

namespace finite_place_sum
variable {T : σ → L} {a b : L} {D D' : ℕ} {B B' : ℝ}
theorem matrix_relation_of_mem (h : finite_place_sum T a D B) : a ∈ divisor_section_space_1 T := mem_field_of_mem_valuation_set h.1
theorem mono (h : finite_place_sum T a D B) (hD : D ≤ D') (hB : B ≤ B') : finite_place_sum T a D' B' :=
  ⟨h.1, fun φ ρ h1 h2 => normalized_inverse_mono (norm_nonneg _) (h.2 φ ρ h1 h2) h1 hD hB⟩
theorem add (h : finite_place_sum T a D B) (h' : finite_place_sum T b D B') : finite_place_sum T (a + b) D (B + B') :=
  ⟨add_mem h.1 h'.1, fun φ ρ h1 h2 => by
    rw [has_value_at_add φ h.matrix_relation_of_mem h'.matrix_relation_of_mem, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.2 φ ρ h1 h2) (h'.2 φ ρ h1 h2))⟩
theorem fg_adjoin_and_is_transcendence_basis (h : finite_place_sum T a D B) (h' : finite_place_sum T b D B') : finite_place_sum T (a - b) D (B + B') :=
  ⟨sub_mem h.1 h'.1, fun φ ρ h1 h2 => by
    rw [val_sub_1 φ h.matrix_relation_of_mem h'.matrix_relation_of_mem, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h.2 φ ρ h1 h2) (h'.2 φ ρ h1 h2))⟩
theorem exi_106 (h : finite_place_sum T a D B) : finite_place_sum T (-a) D B :=
  ⟨neg_mem h.1, fun φ ρ h1 h2 => by rw [val_flip_signs φ h.matrix_relation_of_mem, norm_neg]; exact h.2 φ ρ h1 h2⟩
theorem mul (h : finite_place_sum T a D B) (h' : finite_place_sum T b D' B') : finite_place_sum T (a * b) (D + D') (B * B') :=
  ⟨mul_mem h.1 h'.1, fun φ ρ h1 h2 => by
    rw [residue_congr_mul φ h.matrix_relation_of_mem h'.matrix_relation_of_mem]; exact normalized_inverse_data_mul_2 (h.2 φ ρ h1 h2) (h'.2 φ ρ h1 h2)⟩
theorem tendsto_of_flat_valuation_transfer : finite_place_sum T 1 0 1 := ⟨one_mem _, fun φ ρ _ _ => by simp⟩
theorem power_series_condition_map (n : ℤ) : finite_place_sum T (n : L) 0 |(n : ℝ)| := ⟨intCast_mem _ n, fun φ ρ _ _ => by simp⟩
theorem natCast (n : ℕ) : finite_place_sum T (n : L) 0 n := ⟨natCast_mem _ n, fun φ ρ _ _ => by simp⟩
theorem exists_complex_lattice_realization (i : σ) : finite_place_sum T (T i) 1 1 := ⟨generator_mem_1 T i, fun φ ρ _ h2 => by simpa using h2 i⟩
theorem pow (h : finite_place_sum T a D B) (n : ℕ) : finite_place_sum T (a ^ n) (n * D) (B ^ n) := by
  induction n with
  | zero => simpa using tendsto_of_flat_valuation_transfer
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact ih.mul h
theorem pol_100 {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, finite_place_sum T (f i) D B) :
    finite_place_sum T (∑ i ∈ s, f i) D (s.card * B) :=
  ⟨sum_mem fun i hi => (h i hi).1, fun φ ρ h1 h2 => by
    rw [place_val_linear_combination φ s fun i hi => (h i hi).matrix_relation_of_mem, mul_assoc, ← nsmul_eq_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).2 φ ρ h1 h2)⟩
theorem witt_filtration_finset_prod {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, finite_place_sum T (f i) D B) :
    finite_place_sum T (∏ i ∈ s, f i) (s.card * D) (B ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_of_flat_valuation_transfer
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ', Nat.succ_mul, add_comm]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
theorem comp {τ : Type} {f : MvPolynomial τ ℤ} {x : τ → L} {E : ℕ} {W : ℝ} (h : ClosedProjectiveEmbedding f D B) (hW : 1 ≤ W)
    (hx : ∀ i, finite_place_sum T (x i) E W) : finite_place_sum T (aeval x f) (E * D) (B * W ^ D) :=
  ⟨aeval_mem_of_integral_coeffs _ (fun i => (hx i).1) f, fun φ ρ h1 h2 => by
    have := h (fun i => val φ (x i)) (W * ρ ^ E) (one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ h1))
      fun i => (hx i).2 φ ρ h1 h2
    rw [mul_pow, ← pow_mul, ← mul_assoc] at this
    rw [place_aeval φ fun i => (hx i).matrix_relation_of_mem]
    exact this⟩
theorem map_pow_and_aeval_of_map_mul_right {f : MvPolynomial σ ℤ} (h : ClosedProjectiveEmbedding f D B) : finite_place_sum T (aeval T f) D B := by
  simpa using comp h le_rfl (exists_complex_lattice_realization (T := T))
theorem map (h : finite_place_sum T a D B) (g : L →+* L) (hg : ∀ i, g (T i) = T i) : finite_place_sum T (g a) D B := by
  refine ⟨map_mem_valuation_subring_of_fixing_family g hg h.1, fun φ ρ h1 h2 => ?_⟩
  have e : ∀ b ∈ divisor_section_space_1 T, val (φ.comp (g.restrict (divisor_section_space_1 T) (divisor_section_space_1 T) fun x hx => map_mem_divisor_section_space g hg hx)) b = val φ (g b) :=
    fun b hb => by rw [val_of_cross_mul _ hb, val_of_cross_mul _ (map_mem_divisor_section_space g hg hb)]; rfl
  rw [← e a h.matrix_relation_of_mem]
  exact h.2 _ ρ h1 fun i => by rw [e _ (coordinate_mem_generated T i), hg]; exact h2 i
end finite_place_sum

section
variable [CharZero L] {T : σ → L}
theorem mem_matrix_submodule (T : σ → L) (i : σ) : T i ∈ matrix_submodule T := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
theorem alg_equiv_fix_generator (g : L ≃ₐ[matrix_submodule T] L) (i : σ) : g (T i) = T i := g.commutes ⟨T i, mem_matrix_submodule T i⟩
theorem finite_place_sum.algebraic_adjoin_of_dimension_gap {a : L} {D : ℕ} {B : ℝ} (h : finite_place_sum T a D B) (g : L ≃ₐ[matrix_submodule T] L) : finite_place_sum T (g a) D B :=
  h.map (g : L →+* L) (alg_equiv_fix_generator g)
theorem eval_int_mv_polynomial_injective (h : AlgebraicIndependent ℚ T) : Function.Injective (eval_int_mv_polynomial T) :=
  algebraicIndependent_iff_injective_aeval.1 (h.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int)
end

end SiegelGeometry.scalar_extension_condition_1
