import P.NumberFieldCoordinateConditions_M19956
import P.AlgebraicIndependentOfAdjoinEqTop_M04188

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations

theorem weight_le_of_valuation_le {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : x ≤ y ↔ eta_100 x < eta_100 y ∨ eta_100 x = eta_100 y ∧ sum_109 y ≤ sum_109 x := by
  lift x to Multiplicative (ℝ ×ₗ ℤ) using hx
  lift y to Multiplicative (ℝ ×ₗ ℤ) using hy
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  simp [eta_100, sum_109]

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D)
local notation "ι" => algebraMap K F

theorem optional_place_transition_le {g h : F} (d : S.Dir) (a : S.w d g ≤ S.w d h) : S.wei_121 g ≤ S.wei_121 h := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have hh : h ≠ 0 := by rintro rfl; simp [hg] at a
  rw [weight_le_of_valuation_le (by simpa using hg) (by simpa using hh)] at a ⊢
  rw [S.size, S.size] at a
  rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]
  exact a.imp id fun b => ⟨b.1, le_rfl⟩
theorem weight_lt_of_index_lt {g h : F} (d : S.Dir) (a : S.wei_121 g < S.wei_121 h) : S.w d g < S.w d h :=
  lt_of_not_ge fun b => a.not_ge (optional_place_transition_le S d b)
theorem direction_weight_lt_one_1 {g : F} (d : S.Dir) (a : S.wei_121 g < 1) : S.w d g < 1 := by
  simpa using weight_lt_of_index_lt S (h := 1) d (by simpa using a)
theorem direction_le_constant_iff_order_nonneg {g : F} {c : K} (d : S.Dir) (hg : g ≠ 0) (a : S.wei_121 g = S.wei_121 (ι c)) :
    S.w d g ≤ S.w d (ι c) ↔ 0 ≤ sum_109 (S.w d g) := by
  have hc : ι c ≠ 0 := fun e => by simp [e, hg] at a
  rw [weight_le_of_valuation_le (by simpa using hg) ((S.w d).ne_zero_iff.2 hc), S.size, S.size, a, S.const]
  simp

abbrev complex_embedding_condition : Type := IsLocalRing.ResidueField S.wei_121.valuationSubring
def derivation_residue_set (f : F) : complex_embedding_condition S := if h : S.wei_121 f ≤ 1 then IsLocalRing.residue S.wei_121.valuationSubring ⟨f, h⟩ else 0
variable {S} {f g : F}
theorem linear_map_eq_on_root_span (a : S.wei_121 f ≤ 1) : derivation_residue_set S f = IsLocalRing.residue S.wei_121.valuationSubring ⟨f, a⟩ := dif_pos a
theorem derivation_residue_set_add (a : S.wei_121 f ≤ 1) (b : S.wei_121 g ≤ 1) : derivation_residue_set S (f + g) = derivation_residue_set S f + derivation_residue_set S g := by
  rw [linear_map_eq_on_root_span a, linear_map_eq_on_root_span b, linear_map_eq_on_root_span (S.wei_121.map_add_le a b), ← map_add]; rfl
theorem set_lintegral_le_mul_of_subset (a : S.wei_121 f ≤ 1) (b : S.wei_121 g ≤ 1) : S.wei_121 (f * g) ≤ 1 := by rw [map_mul]; exact mul_le_one' a b
theorem derivation_residue_set_mul (a : S.wei_121 f ≤ 1) (b : S.wei_121 g ≤ 1) : derivation_residue_set S (f * g) = derivation_residue_set S f * derivation_residue_set S g := by
  rw [linear_map_eq_on_root_span a, linear_map_eq_on_root_span b, linear_map_eq_on_root_span (set_lintegral_le_mul_of_subset a b), ← map_mul]; rfl
theorem residue_action_one : derivation_residue_set S 1 = 1 := by rw [linear_map_eq_on_root_span (by simp)]; exact map_one _
theorem residue_eq_zero_iff_lt_one (a : S.wei_121 f ≤ 1) : derivation_residue_set S f = 0 ↔ S.wei_121 f < 1 := by
  rw [linear_map_eq_on_root_span a, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
theorem residue_eq_zero_of_weight_lt_one (a : S.wei_121 f < 1) : derivation_residue_set S f = 0 := (residue_eq_zero_iff_lt_one a.le).2 a
theorem residue_sub (a : S.wei_121 f ≤ 1) (b : S.wei_121 g ≤ 1) : derivation_residue_set S (f - g) = derivation_residue_set S f - derivation_residue_set S g := by
  rw [eq_sub_iff_add_eq, ← derivation_residue_set_add (S.wei_121.map_sub_le a b) b, sub_add_cancel]
theorem mem_residue_set_iff_conjugate (a : S.wei_121 f ≤ 1) (b : S.wei_121 g ≤ 1) : derivation_residue_set S f = derivation_residue_set S g ↔ S.wei_121 (f - g) < 1 := by
  rw [← residue_eq_zero_iff_lt_one (S.wei_121.map_sub_le a b), residue_sub a b, sub_eq_zero]
theorem exists_bounded_representative_2 (x : complex_embedding_condition S) : ∃ f, S.wei_121 f ≤ 1 ∧ derivation_residue_set S f = x := by
  obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective x
  exact ⟨f, f.2, linear_map_eq_on_root_span f.2⟩
def up (x : complex_embedding_condition S) : F := (exists_bounded_representative_2 x).choose
theorem valuation_lift_bound (x : complex_embedding_condition S) : S.wei_121 (up x) ≤ 1 := (exists_bounded_representative_2 x).choose_spec.1
theorem valuation_residue_lift_sub_lt_one (a : S.wei_121 f ≤ 1) : S.wei_121 (up (derivation_residue_set S f) - f) < 1 := (mem_residue_set_iff_conjugate (valuation_lift_bound _) a).1 (exists_bounded_representative_2 _).choose_spec.2
def elliptic_quotient_parameter (d : S.Dir) (x : complex_embedding_condition S) : Γ := if x = 0 then 0 else S.w d (up x)
theorem residue_parameter_eq_weight (d : S.Dir) (a : S.wei_121 f = 1) : elliptic_quotient_parameter d (derivation_residue_set S f) = S.w d f := by
  rw [elliptic_quotient_parameter, if_neg (fun e => ((residue_eq_zero_iff_lt_one a.le).1 e).ne a)]
  exact (S.w d).map_eq_of_sub_lt (weight_lt_of_index_lt S d (a ▸ valuation_residue_lift_sub_lt_one a.le))
theorem elliptic_quotient_parameter_zero (d : S.Dir) : elliptic_quotient_parameter d 0 = 0 := if_pos rfl
theorem residue_parameter_le_value (d : S.Dir) (a : S.wei_121 f ≤ 1) : elliptic_quotient_parameter d (derivation_residue_set S f) ≤ S.w d f := by
  rcases a.lt_or_eq with b | b
  · rw [residue_eq_zero_of_weight_lt_one b, elliptic_quotient_parameter_zero]; exact zero_le'
  · exact (residue_parameter_eq_weight d b).le
theorem exists_unit_with_residue (x : complex_embedding_condition S) : x = 0 ∨ ∃ f, S.wei_121 f = 1 ∧ derivation_residue_set S f = x := by
  obtain ⟨f, a, rfl⟩ := exists_bounded_representative_2 x
  exact a.lt_or_eq.imp residue_eq_zero_of_weight_lt_one fun b => ⟨f, b, rfl⟩
def val (d : S.Dir) : Valuation (complex_embedding_condition S) Γ where
  toFun := elliptic_quotient_parameter d
  map_zero' := elliptic_quotient_parameter_zero d
  map_one' := by rw [← residue_action_one, residue_parameter_eq_weight d (by simp), map_one]
  map_mul' x y := by
    rcases exists_unit_with_residue x with rfl | ⟨f, a, rfl⟩
    · rw [zero_mul, elliptic_quotient_parameter_zero, zero_mul]
    rcases exists_unit_with_residue y with rfl | ⟨g, b, rfl⟩
    · rw [mul_zero, elliptic_quotient_parameter_zero, mul_zero]
    rw [← derivation_residue_set_mul a.le b.le, residue_parameter_eq_weight d a, residue_parameter_eq_weight d b, residue_parameter_eq_weight d (by rw [map_mul, a, b, one_mul]), map_mul]
  map_add_le_max' x y := by
    show elliptic_quotient_parameter d (x + y) ≤ max (elliptic_quotient_parameter d x) (elliptic_quotient_parameter d y)
    rcases exists_unit_with_residue x with rfl | ⟨f, a, rfl⟩
    · rw [zero_add]; exact le_max_right _ _
    rcases exists_unit_with_residue y with rfl | ⟨g, b, rfl⟩
    · rw [add_zero]; exact le_max_left _ _
    rw [← derivation_residue_set_add a.le b.le, residue_parameter_eq_weight d a, residue_parameter_eq_weight d b]
    exact (residue_parameter_le_value d (S.wei_121.map_add_le a.le b.le)).trans ((S.w d).map_add f g)
theorem residue_action_apply (d : S.Dir) (x : complex_embedding_condition S) : val d x = elliptic_quotient_parameter d x := rfl
variable (S) in
def algebraic_relation_of_cofinite_specializations : Subfield (complex_embedding_condition S) where
  carrier := {x | ∃ c : K, S.wei_121 (ι c) ≤ 1 ∧ derivation_residue_set S (ι c) = x}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, by rw [map_mul]; exact set_lintegral_le_mul_of_subset ha hb, by rw [map_mul, derivation_residue_set_mul ha hb]⟩
  one_mem' := ⟨1, by simp, by rw [map_one, residue_action_one]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, by rw [map_add]; exact S.wei_121.map_add_le ha hb, by rw [map_add, derivation_residue_set_add ha hb]⟩
  zero_mem' := ⟨0, by simp, residue_eq_zero_of_weight_lt_one (by simp)⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨-a, by simpa using ha, ?_⟩
    rw [map_neg, ← zero_sub, residue_sub (by simp) ha, residue_eq_zero_of_weight_lt_one (by simp), zero_sub]
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    rcases ha.lt_or_eq with b | b
    · exact ⟨0, by simp, by rw [residue_eq_zero_of_weight_lt_one b, inv_zero, residue_eq_zero_of_weight_lt_one (by simp)]⟩
    · have h0 : ι a ≠ 0 := fun e => by simp [e] at b
      have h1 : S.wei_121 (ι a⁻¹) ≤ 1 := by rw [map_inv₀, map_inv₀, b, inv_one]
      refine ⟨a⁻¹, h1, eq_inv_of_mul_eq_one_left ?_⟩
      rw [← derivation_residue_set_mul h1 ha, map_inv₀, inv_mul_cancel₀ h0, residue_action_one]

theorem ae_smul_norm_le_of_kernel_ne_zero : S.wei_121 2 < 1 := by simpa using S.small
theorem valuation_mul_lt_one_of_le_of_lt_1 (a : S.wei_121 f < 1) (b : S.wei_121 g ≤ 1) : S.wei_121 (f * g) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le a b

theorem residue_square_approximation (h : LevelSeven_1.direction_set_condition_1 S ∅) : ∃ c : K, c ≠ 0 ∧ (∀ g, S.wei_121 (D g / ι c) ≤ S.wei_121 g) ∧
    (∀ g, S.wei_121 g ≤ 1 → S.wei_121 (D g / ι c) < 1 → ∃ a, S.wei_121 a ≤ 1 ∧ S.wei_121 (g - a * a) < 1) ∧
    ∀ g d, S.wei_121 g = 1 → S.wei_121 (D g / ι c) = 1 → S.w d g ≤ 1 → S.w d (D g / ι c) ≤ 1 := by
  obtain ⟨τ, ⟨⟨h0, h1, h2⟩, h3⟩, h4, h5⟩ := h
  obtain ⟨c, hc⟩ := S.scale (D τ / τ)
  have c0 : ι c ≠ 0 := fun e => by simp [e, h0, h4] at hc
  have p1 : 0 < S.wei_121 (ι c) := zero_lt_iff.2 (S.wei_121.ne_zero_iff.2 c0)
  have p2 : 0 < S.wei_121 τ := zero_lt_iff.2 (S.wei_121.ne_zero_iff.2 h0)
  have e : S.wei_121 (D τ) = S.wei_121 (ι c) * S.wei_121 τ := by rw [← hc, ← map_mul, div_mul_cancel₀ _ h0]
  have hE : ∀ g, S.wei_121 (D g / ι c) ≤ S.wei_121 g := fun g => by
    have := h3 g
    rw [map_mul, e, ← mul_assoc] at this
    rw [map_div₀, div_le_iff₀ p1]; exact le_of_mul_le_mul_right this p2
  refine ⟨c, fun z => c0 (by rw [z, map_zero]), hE, fun g hg hD => ?_, fun g d hg hD hd => ?_⟩
  · obtain ⟨a, b, hr⟩ := h2 g
    have r1 : S.wei_121 (g - a ^ 2 - τ * b ^ 2) < 1 := hr.trans_lt (mul_lt_one_of_lt_of_le ae_smul_norm_le_of_kernel_ne_zero hg)
    have r2 : S.wei_121 (a ^ 2 + τ * b ^ 2) ≤ 1 := by
      have := S.wei_121.map_sub_le hg r1.le
      rwa [show g - (g - a ^ 2 - τ * b ^ 2) = a ^ 2 + τ * b ^ 2 by ring] at this
    rw [h1, max_le_iff] at r2
    have ha : S.wei_121 a ≤ 1 := (pow_le_one_iff_of_nonneg zero_le' two_ne_zero).1 r2.1
    have hb : S.wei_121 (τ * b * (D b / ι c)) ≤ 1 := by
      refine le_trans ?_ r2.2
      rw [map_mul, map_mul, mul_assoc, pow_two]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hE b))
    have add_le_mul_add_div : S.wei_121 (D τ / ι c * b ^ 2) < 1 := by
      have := S.wei_121.map_sub_lt (S.wei_121.map_sub_lt (S.wei_121.map_sub_lt hD ((hE _).trans_lt r1))
        (valuation_mul_lt_one_of_le_of_lt_1 ae_smul_norm_le_of_kernel_ne_zero (set_lintegral_le_mul_of_subset ha ((hE a).trans ha)))) (valuation_mul_lt_one_of_le_of_lt_1 ae_smul_norm_le_of_kernel_ne_zero hb)
      convert this using 2
      simp only [map_sub, pow_two, Derivation.leibniz, smul_eq_mul]; ring
    rw [map_mul, map_div₀, e, mul_div_cancel_left₀ _ p1.ne', ← map_mul] at add_le_mul_add_div
    refine ⟨a, ha, ?_⟩
    have := S.wei_121.map_add_lt r1 add_le_mul_add_div
    rwa [show g - a ^ 2 - τ * b ^ 2 + τ * b ^ 2 = g - a * a by ring] at this
  · have symmetric_shear_conjugation : g ≠ 0 := fun z => by simp [z] at hg
    rw [map_div₀, div_eq_one_iff_eq      p1.ne'] at hD
    have d0 : D g ≠ 0 := fun z => by     rw [z, map_zero] at hD; exact p1.ne hD
    have := (h5 g symmetric_shear_conjugation (by rw [map_mul, hD, hg, one_mul, e]) d).2.1
      ((direction_le_constant_iff_order_nonneg S (c := 1) d symmetric_shear_conjugation (by simpa using hg)).1 (by simpa using hd))
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((S.w d).ne_zero_iff.2 c0))]
    exact (direction_le_constant_iff_order_nonneg S d d0 hD).2 this

theorem scaled_derivation_residue_eq {c : K} (hE : ∀ g, S.wei_121 (D g / ι c) ≤ S.wei_121 g) (a : S.wei_121 f ≤ 1) :
    derivation_residue_set S (D (up (derivation_residue_set S f)) / ι c) = derivation_residue_set S (D f / ι c) := by
  rw [mem_residue_set_iff_conjugate ((hE _).trans (valuation_lift_bound _)) ((hE _).trans a), ← sub_div, ← map_sub]
  exact (hE _).trans_lt (valuation_residue_lift_sub_lt_one a)

def toGradedFractionGenerators (h : LevelSeven_1.direction_set_condition_1 S ∅) : GradedFractionGenerators (complex_embedding_condition S) where
  D := S.Dir
  v := val
  C := algebraic_relation_of_cofinite_specializations S
  two := by rw [← one_add_one_eq_two, ← residue_action_one, ← derivation_residue_set_add (by simp) (by simp), one_add_one_eq_two, residue_eq_zero_of_weight_lt_one ae_smul_norm_le_of_kernel_ne_zero]
  const := by
    rintro d _ ⟨c, hc, rfl⟩
    refine (residue_parameter_le_value d hc).trans ?_
    rcases hc.lt_or_eq with b | b
    · exact (direction_weight_lt_one_1 S d b).le
    · simpa using (direction_le_constant_iff_order_nonneg S (c := 1) d (fun z => by simp [z] at b) (by simpa using b)).2 (S.const d c).ge
  reg x hx := by
    rcases exists_unit_with_residue x with rfl | ⟨f, a, rfl⟩
    · exact (algebraic_relation_of_cofinite_specializations S).zero_mem
    obtain ⟨c, hc⟩ := S.regular f fun d => residue_parameter_eq_weight d a ▸ hx d
    have h1 : S.wei_121 (ι c) ≤ 1 := by simpa using S.wei_121.map_sub_le a.le hc.le
    exact ⟨c, h1, ((mem_residue_set_iff_conjugate a.le h1).2 hc).symm⟩
  aev_100 x := derivation_residue_set S (D (up x) / ι (residue_square_approximation h).choose)
  deriv_add_1 x y := by
    have hE := (residue_square_approximation h).choose_spec.2.1
    obtain ⟨f, a, rfl⟩ := exists_bounded_representative_2 x
    obtain ⟨g, b, rfl⟩ := exists_bounded_representative_2 y
    rw [← derivation_residue_set_add a b, scaled_derivation_residue_eq hE a, scaled_derivation_residue_eq hE b, scaled_derivation_residue_eq hE (S.wei_121.map_add_le a b), map_add, add_div,
      derivation_residue_set_add ((hE _).trans a) ((hE _).trans b)]
  deriv_sq_mul x y := by
    have hE := (residue_square_approximation h).choose_spec.2.1
    obtain ⟨f, a, rfl⟩ := exists_bounded_representative_2 x
    obtain ⟨g, b, rfl⟩ := exists_bounded_representative_2 y
    have a2 := set_lintegral_le_mul_of_subset a a
    rw [pow_two, ← derivation_residue_set_mul a a, ← derivation_residue_set_mul a2 b, scaled_derivation_residue_eq hE b, scaled_derivation_residue_eq hE (set_lintegral_le_mul_of_subset a2 b), ← derivation_residue_set_mul a2 ((hE _).trans b),
      mem_residue_set_iff_conjugate ((hE _).trans (set_lintegral_le_mul_of_subset a2 b)) (set_lintegral_le_mul_of_subset a2 ((hE _).trans b))]
    convert valuation_mul_lt_one_of_le_of_lt_1 ae_smul_norm_le_of_kernel_ne_zero (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset a b) ((hE f).trans a)) using 2
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  deriv_one_1 := by
    rw [← residue_action_one, scaled_derivation_residue_eq (residue_square_approximation h).choose_spec.2.1 (by simp)]; exact residue_eq_zero_of_weight_lt_one (by simp)
  ker x hx := by
    obtain ⟨-, hE, h2, -⟩ := (residue_square_approximation h).choose_spec
    obtain ⟨f, a, rfl⟩ := exists_bounded_representative_2 x
    rw [scaled_derivation_residue_eq hE a, residue_eq_zero_iff_lt_one ((hE _).trans a)] at hx
    obtain ⟨b, hb, e⟩ := h2 f a hx
    exact ⟨derivation_residue_set S b, by rw [pow_two, ← derivation_residue_set_mul hb hb, mem_residue_set_iff_conjugate a (set_lintegral_le_mul_of_subset hb hb)]; exact e⟩
  linear_map_bracket_condition d x hx := by
    obtain ⟨-, hE, -, h3⟩ := (residue_square_approximation h).choose_spec
    obtain ⟨f, a, rfl⟩ := exists_bounded_representative_2 x
    rw [scaled_derivation_residue_eq hE a]
    refine (residue_parameter_le_value d ((hE _).trans a)).trans ?_
    rcases ((hE f).trans a).lt_or_eq with b | b
    · exact (direction_weight_lt_one_1 S d b).le
    · have a1 : S.wei_121 f = 1 := le_antisymm a (b ▸ hE f)
      exact h3 f d a1 b (residue_parameter_eq_weight d a1 ▸ hx)

end w_arith.ValueGroupArithmetic
