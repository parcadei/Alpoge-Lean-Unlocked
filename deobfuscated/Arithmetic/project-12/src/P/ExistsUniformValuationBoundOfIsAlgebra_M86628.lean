import P.NumberFieldCoordinateConditions_M19956

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

variable (K : Type) {F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

class AttainedValuationBound (t : F) : Prop where
  ex : ∀ g, ∃ c : K, (∀ w ∈ ValuationIntegralityCriterion K t, w g ≤ w (ι c)) ∧ ∃ w ∈ ValuationIntegralityCriterion K t, w g = w (ι c)

variable {K} in
theorem Frame.etale_solution_iff {D : Derivation K F F} {t : F} (Φ : Frame D t) : AttainedValuationBound K t := ⟨fun g => by
  haveI := Φ.finite
  haveI : Nonempty Φ.V := ⟨Φ.root⟩
  choose c hc using fun x => (Φ.S x).scale g
  obtain ⟨x, hx⟩ := Finite.exists_max fun x => ‖c x‖
  refine ⟨c x, fun w hw => ?_, _, Φ.pow_dvd_of_mem_sup_span x, hc x⟩
  obtain ⟨y, hy⟩ := Φ.exists_theta_mem_mul_with_smul_identity w hw
  exact (hy _ _).1 ((hc y).le.trans (((Φ.pow_dvd_of_mem_sup_span y).1 _ _).2 (hx y)))⟩

variable (t : F) [h : AttainedValuationBound K t]
def exists_fixed_tripotent_of_idempotent (g : F) : ℝ := ‖(h.ex g).choose‖
variable {K t}
theorem exists_norm_representative (g : F) : ∃ c : K, exists_fixed_tripotent_of_idempotent K t g = ‖c‖ := ⟨_, rfl⟩
theorem nonneg_of_subadditive_homogeneous (g : F) : 0 ≤ exists_fixed_tripotent_of_idempotent K t g := norm_nonneg _
theorem sqrt_error_le_log_bound {g : F} {c : K} : exists_fixed_tripotent_of_idempotent K t g ≤ ‖c‖ ↔ ∀ w ∈ ValuationIntegralityCriterion K t, w g ≤ w (ι c) := by
  obtain ⟨h1, w, hw, e⟩ := (h.ex g).choose_spec
  exact ⟨fun a v wed_100 => (h1 v wed_100).trans ((wed_100.1 _ _).2 a), fun a => (hw.1 _ _).1 (e ▸ a w hw)⟩
theorem norm_lt_iff_all_valuations_lt {g : F} {c : K} : exists_fixed_tripotent_of_idempotent K t g < ‖c‖ ↔ ∀ w ∈ ValuationIntegralityCriterion K t, w g < w (ι c) := by
  obtain ⟨h1, w, hw, e⟩ := (h.ex g).choose_spec
  refine ⟨fun a v wed_100 => (h1 v wed_100).trans_lt (lt_of_not_ge fun b => a.not_ge ((wed_100.1 _ _).1 b)), fun a => ?_⟩
  exact lt_of_not_ge fun b => (a w hw).not_ge (e ▸ (hw.1 _ _).2 b)
theorem integral_iff_all_valuations_le_one {g : F} : exists_fixed_tripotent_of_idempotent K t g ≤ 1 ↔ ∀ w ∈ ValuationIntegralityCriterion K t, w g ≤ 1 := by simpa using sqrt_error_le_log_bound (g := g) (c := (1 : K))
theorem sup_lt_one_iff_all_lt_one {g : F} : exists_fixed_tripotent_of_idempotent K t g < 1 ↔ ∀ w ∈ ValuationIntegralityCriterion K t, w g < 1 := by simpa using norm_lt_iff_all_valuations_lt (g := g) (c := (1 : K))
theorem map_of_real_one_add_ad (c : K) : exists_fixed_tripotent_of_idempotent K t (ι c) = ‖c‖ := by
  obtain ⟨-, w, hw, -⟩ := (h.ex 0).choose_spec
  exact le_antisymm (sqrt_error_le_log_bound.2 fun _ _ => le_rfl) (le_of_not_gt fun a => (norm_lt_iff_all_valuations_lt.1 a w hw).false)
theorem valuation_transform_zero : exists_fixed_tripotent_of_idempotent K t 0 = 0 := by simpa using map_of_real_one_add_ad (t := t) (0 : K)
theorem valuation_realization_apply : exists_fixed_tripotent_of_idempotent K t 1 = 1 := by simpa using map_of_real_one_add_ad (t := t) (1 : K)
theorem value_two_eq_norm : exists_fixed_tripotent_of_idempotent K t 2 = ‖(2 : K)‖ := by simpa [map_ofNat] using map_of_real_one_add_ad (t := t) (2 : K)
theorem eq_zero_of_degree_nonpositive {g : F} (e : exists_fixed_tripotent_of_idempotent K t g ≤ 0) : g = 0 := by
  obtain ⟨-, w, hw, -⟩ := (h.ex 0).choose_spec
  simpa using sqrt_error_le_log_bound (c := (0 : K)).1 (by simpa using e) w hw
theorem parameter_mul_neg (g : F) : exists_fixed_tripotent_of_idempotent K t (-g) = exists_fixed_tripotent_of_idempotent K t g := by
  obtain ⟨c, e⟩ := exists_norm_representative (K := K) (t := t) g
  obtain ⟨c', e'⟩ := exists_norm_representative (K := K) (t := t) (-g)
  exact le_antisymm (e ▸ sqrt_error_le_log_bound.2 fun w hw => by simpa using sqrt_error_le_log_bound.1 e.le w hw)
    (e' ▸ sqrt_error_le_log_bound.2 fun w hw => by simpa using sqrt_error_le_log_bound.1 e'.le w hw)
theorem permuted_tripotent_estimate (f g : F) : exists_fixed_tripotent_of_idempotent K t (f + g) ≤ max (exists_fixed_tripotent_of_idempotent K t f) (exists_fixed_tripotent_of_idempotent K t g) := by
  obtain ⟨c, e⟩ : ∃ c : K, max (exists_fixed_tripotent_of_idempotent K t f) (exists_fixed_tripotent_of_idempotent K t g) = ‖c‖ := by
    rcases max_choice (exists_fixed_tripotent_of_idempotent K t f) (exists_fixed_tripotent_of_idempotent K t g) with a | a <;> rw [a] <;> exact exists_norm_representative _
  rw [e]
  exact sqrt_error_le_log_bound.2 fun w hw => w.map_add_le (sqrt_error_le_log_bound.1 (e ▸ le_max_left _ _) w hw) (sqrt_error_le_log_bound.1 (e ▸ le_max_right _ _) w hw)
theorem value_group_bound_mul (f g : F) : exists_fixed_tripotent_of_idempotent K t (f * g) ≤ exists_fixed_tripotent_of_idempotent K t f * exists_fixed_tripotent_of_idempotent K t g := by
  obtain ⟨c, e⟩ := exists_norm_representative (K := K) (t := t) f
  obtain ⟨c', e'⟩ := exists_norm_representative (K := K) (t := t) g
  rw [e, e', ← norm_mul]
  exact sqrt_error_le_log_bound.2 fun w hw => by
    rw [map_mul, map_mul, map_mul]; exact mul_le_mul' (sqrt_error_le_log_bound.1 e.le w hw) (sqrt_error_le_log_bound.1 e'.le w hw)
theorem local_value_pow (f : F) (n : ℕ) : exists_fixed_tripotent_of_idempotent K t (f ^ n) = exists_fixed_tripotent_of_idempotent K t f ^ n := by
  obtain ⟨h1, w, hw, e⟩ := (h.ex f).choose_spec
  show _ = ‖_‖ ^ n
  rw [← norm_pow]
  refine le_antisymm (sqrt_error_le_log_bound.2 fun v wed_100 => ?_) (le_of_not_gt fun a => ?_)
  · rw [map_pow, map_pow, map_pow]; exact pow_le_pow_left' (h1 v wed_100) n
  · have := norm_lt_iff_all_valuations_lt.1 a w hw
    rw [map_pow, map_pow, map_pow, ← e] at this; exact this.false
theorem action_equivariant_and_weight_invariant (c : K) (g : F) : exists_fixed_tripotent_of_idempotent K t (ι c * g) = ‖c‖ * exists_fixed_tripotent_of_idempotent K t g := by
  refine le_antisymm (by simpa [map_of_real_one_add_ad] using value_group_bound_mul (K := K) (t := t) (ι c) g) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using nonneg_of_subadditive_homogeneous _
  · have := value_group_bound_mul (K := K) (t := t) (ι c⁻¹) (ι c * g)
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul, map_of_real_one_add_ad, norm_inv] at this
    rwa [← le_inv_mul_iff₀ (norm_pos_iff.2 hc)]
theorem normalized_tuple_value (c : K) (g : F) : exists_fixed_tripotent_of_idempotent K t (g / ι c) = exists_fixed_tripotent_of_idempotent K t g / ‖c‖ := by
  rw [div_eq_inv_mul, ← map_inv₀, action_equivariant_and_weight_invariant, norm_inv, div_eq_inv_mul]
theorem local_value_parameter_le_one : exists_fixed_tripotent_of_idempotent K t t ≤ 1 := integral_iff_all_valuations_le_one.2 fun w hw => by
  have := hw.2 Polynomial.X
  simp at this; exact this.le
theorem le_of_value_le {g : F} {r : ℝ} (a : exists_fixed_tripotent_of_idempotent K t g ≤ r) : Le K t g r := fun w hw _ hc => sqrt_error_le_log_bound.1 (a.trans hc) w hw
theorem presentation_of_height_lt {g : F} {r : ℝ} (a : exists_fixed_tripotent_of_idempotent K t g < r) : IntegralLieBracketBasis K t g r := ⟨_, a, le_of_value_le le_rfl⟩
theorem Le.exists_fixed_tripotent_of_idempotent {g : F} {c : K} (a : Le K t g ‖c‖) : exists_fixed_tripotent_of_idempotent K t g ≤ ‖c‖ := sqrt_error_le_log_bound.2 fun w hw => a w hw c le_rfl
theorem Le.val_173 {g : F} (a : Le K t g 1) : ValueGroupArithmetic.exists_fixed_tripotent_of_idempotent K t g ≤ 1 := by simpa using Le.exists_fixed_tripotent_of_idempotent (c := (1 : K)) (by simpa using a)

omit h in
theorem cubic_ne_zero_on_polydisc [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) {x : ℝ} (hx : x < 1) : ∃ u : K, x ≤ ‖u‖ ∧ ‖u‖ < 1 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hx
  have n0 : n ≠ 0 := by rintro rfl; norm_num at hn
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (Nat.pos_of_ne_zero n0)
  have e : ‖u‖ ^ n = 1 / 2 := by rw [← norm_pow, hu, h2]
  exact ⟨u, (lt_of_pow_lt_pow_left₀ n (norm_nonneg _) (e ▸ hn)).le,
    (pow_lt_one_iff_of_nonneg (norm_nonneg _) n0).1 (by rw [e]; norm_num)⟩
theorem Le.value_group_bound_le [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) {g : F} {r : ℝ} (a : Le K t g r) :
    ValueGroupArithmetic.exists_fixed_tripotent_of_idempotent K t g ≤ max r 0 := by
  by_contra b
  obtain ⟨c, e⟩ := exists_norm_representative (K := K) (t := t) g
  rw [e, not_le, max_lt_iff] at b
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := cubic_ne_zero_on_polydisc h2 ((div_lt_one b.2).2 b.1)
  have := sqrt_error_le_log_bound.2 fun w hw => a w hw (u * c) (by rw [norm_mul]; exact (div_le_iff₀ b.2).1 u1)
  rw [e, norm_mul] at this; nlinarith [b.2]
theorem IntegralLieBracketBasis.exists_fixed_tripotent_of_idempotent [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) {g : F} {r : ℝ} (hr : 0 < r) (a : IntegralLieBracketBasis K t g r) :
    ValueGroupArithmetic.exists_fixed_tripotent_of_idempotent K t g < r := by
  obtain ⟨r', h1, h3⟩ := a
  exact (h3.value_group_bound_le h2).trans_lt (max_lt h1 hr)
omit h in
theorem scale_eq_norm_pow (h2 : ‖(2 : K)‖ = 1 / 2) {c : K} (hc : c ^ 16 = 2) (m : ℕ) (q : ℝ) (hq : q = m / 16) :
    arithmetic_function_family_of_intertwining q = ‖c ^ m‖ := by
  have e : ‖c‖ = (2 : ℝ) ^ (-(1 / 16 : ℝ)) := by
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) (by norm_num : 16 ≠ 0)).1 ?_
    rw [← norm_pow, hc, h2, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [norm_pow, e, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), arithmetic_function_family_of_intertwining, hq]; congr 1; ring

theorem ad {f g : F} {r : ℝ} (a : exists_fixed_tripotent_of_idempotent K t f ≤ r) (b : exists_fixed_tripotent_of_idempotent K t g ≤ r) : exists_fixed_tripotent_of_idempotent K t (f + g) ≤ r := (permuted_tripotent_estimate f g).trans (max_le a b)
theorem add_lt_of_lt_1 {f g : F} {r : ℝ} (a : exists_fixed_tripotent_of_idempotent K t f < r) (b : exists_fixed_tripotent_of_idempotent K t g < r) : exists_fixed_tripotent_of_idempotent K t (f + g) < r :=
  (permuted_tripotent_estimate f g).trans_lt (max_lt a b)
theorem exists_subst_hom_preserving_constant {f g : F} {r : ℝ} (a : exists_fixed_tripotent_of_idempotent K t f ≤ r) (b : exists_fixed_tripotent_of_idempotent K t g ≤ r) : exists_fixed_tripotent_of_idempotent K t (f - g) ≤ r := by
  rw [sub_eq_add_neg]; exact ad a (by rwa [parameter_mul_neg])
theorem local_sub_lt {f g : F} {r : ℝ} (a : exists_fixed_tripotent_of_idempotent K t f < r) (b : exists_fixed_tripotent_of_idempotent K t g < r) : exists_fixed_tripotent_of_idempotent K t (f - g) < r := by
  rw [sub_eq_add_neg]; exact add_lt_of_lt_1 a (by rwa [parameter_mul_neg])
theorem scaled_det_eq_of_mem_span {f g : F} {r s : ℝ} (a : exists_fixed_tripotent_of_idempotent K t f ≤ r) (b : exists_fixed_tripotent_of_idempotent K t g ≤ s) : exists_fixed_tripotent_of_idempotent K t (f * g) ≤ r * s :=
  (value_group_bound_mul f g).trans (mul_le_mul a b (nonneg_of_subadditive_homogeneous _) ((nonneg_of_subadditive_homogeneous _).trans a))
theorem exists_uniform_valuation_bound_of_is_algebraic {f : F} {r : ℝ} (a : exists_fixed_tripotent_of_idempotent K t f ≤ r) (n : ℕ) : exists_fixed_tripotent_of_idempotent K t (f ^ n) ≤ r ^ n := by
  rw [local_value_pow]; exact pow_le_pow_left₀ (nonneg_of_subadditive_homogeneous _) a n

variable (K t)
def complex_function_subalgebra : Subring F where
  carrier := {g | exists_fixed_tripotent_of_idempotent K t g ≤ 1}
  mul_mem' a b := by simpa using scaled_det_eq_of_mem_span a b
  one_mem' := valuation_realization_apply.le
  add_mem' a b := ad a b
  zero_mem' := valuation_transform_zero.le.trans zero_le_one
  neg_mem' a := (parameter_mul_neg _).le.trans a
def theta_pair_condition (r : ℝ) (hr : 0 < r) : Ideal (complex_function_subalgebra K t) where
  carrier := {g | exists_fixed_tripotent_of_idempotent K t g < r}
  add_mem' a b := add_lt_of_lt_1 a b
  zero_mem' := valuation_transform_zero.le.trans_lt hr
  smul_mem' c x a := lt_of_le_of_lt (by simpa using scaled_det_eq_of_mem_span c.2 (le_refl (exists_fixed_tripotent_of_idempotent K t (x : F)))) a
variable {K t}
theorem mem_theta_pair_iff {r : ℝ} {hr : 0 < r} {g : complex_function_subalgebra K t} : g ∈ theta_pair_condition K t r hr ↔ exists_fixed_tripotent_of_idempotent K t g < r := Iff.rfl

omit h
theorem IsFiniteOrbitCover.c (c : K) : ι c ∈ IsFiniteOrbitCover K t 0 := fun u hu => by
  rcases eq_or_ne (u (ι c)) 0 with e | e
  · simp [e]
  · have a := hu.1 (ι c); have b := hu.2 c
    obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.1 e
    rw [← hx] at a b ⊢
    simp [eta_100, sum_109] at a b
    have : x = 1 := by
      apply Multiplicative.toAdd.injective; apply ofLex.injective; ext <;> simp [a, b]
    simp [this]
theorem IsFiniteOrbitCover.mono {g : F} {j k : ℕ} (a : g ∈ IsFiniteOrbitCover K t j) (e : j ≤ k) : g ∈ IsFiniteOrbitCover K t k :=
  fun u hu => (a u hu).trans (pow_le_pow_right' (le_max_left _ _) e)
theorem IsFiniteOrbitCover.hom_200 : t ∈ IsFiniteOrbitCover K t 1 := fun u _ => by simp
theorem IsFiniteOrbitCover.tendsto_of_flat_valuation_transfer : (1 : F) ∈ IsFiniteOrbitCover K t 0 := fun u _ => by simp
theorem IsFiniteOrbitCover.mul {f g : F} {j k : ℕ} (a : f ∈ IsFiniteOrbitCover K t j) (b : g ∈ IsFiniteOrbitCover K t k) : f * g ∈ IsFiniteOrbitCover K t (j + k) :=
  fun u hu => by rw [map_mul, pow_add]; exact mul_le_mul' (a u hu) (b u hu)
theorem IsFiniteOrbitCover.pow {f : F} {j : ℕ} (a : f ∈ IsFiniteOrbitCover K t j) (n : ℕ) : f ^ n ∈ IsFiniteOrbitCover K t (j * n) :=
  fun u hu => by rw [map_pow, pow_mul]; exact pow_le_pow_left' (a u hu) n
theorem IsFiniteOrbitCover.add {f g : F} {j k : ℕ} (a : f ∈ IsFiniteOrbitCover K t j) (b : g ∈ IsFiniteOrbitCover K t k) : f + g ∈ IsFiniteOrbitCover K t (max j k) :=
  fun u hu => u.map_add_le (IsFiniteOrbitCover.mono a (le_max_left _ _) u hu) (IsFiniteOrbitCover.mono b (le_max_right _ _) u hu)
theorem IsFiniteOrbitCover.fg_adjoin_and_is_transcendence_basis {f g : F} {j k : ℕ} (a : f ∈ IsFiniteOrbitCover K t j) (b : g ∈ IsFiniteOrbitCover K t k) : f - g ∈ IsFiniteOrbitCover K t (max j k) :=
  fun u hu => u.map_sub_le (IsFiniteOrbitCover.mono a (le_max_left _ _) u hu) (IsFiniteOrbitCover.mono b (le_max_right _ _) u hu)
theorem IsFiniteOrbitCover.exi_106 {f : F} {j : ℕ} (a : f ∈ IsFiniteOrbitCover K t j) : -f ∈ IsFiniteOrbitCover K t j := fun u hu => by simpa using a u hu
theorem IsFiniteOrbitCover.hol_100 {f : F} {j : ℕ} (a : f ∈ IsFiniteOrbitCover K t j) (c : K) : f / ι c ∈ IsFiniteOrbitCover K t j := by
  rw [div_eq_mul_inv, ← map_inv₀]; exact IsFiniteOrbitCover.mul a (IsFiniteOrbitCover.c _)
theorem IsFiniteOrbitCover.linear_differential_operator_identity (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : F) ∈ IsFiniteOrbitCover K t 0 := by
  simpa [map_ofNat] using IsFiniteOrbitCover.c (t := t) (OfNat.ofNat n : K)

macro "matrix_specialization_of_nonzero_coord" : tactic => `(tactic| ((with_reducible apply IsFiniteOrbitCover.mono); (focus (repeat' with_reducible first | assumption | exact IsFiniteOrbitCover.hom_200 | exact IsFiniteOrbitCover.c _ | exact IsFiniteOrbitCover.tendsto_of_flat_valuation_transfer | apply IsFiniteOrbitCover.add | apply IsFiniteOrbitCover.fg_adjoin_and_is_transcendence_basis | apply IsFiniteOrbitCover.exi_106 | apply IsFiniteOrbitCover.hol_100 | apply IsFiniteOrbitCover.mul | apply IsFiniteOrbitCover.pow | exact IsFiniteOrbitCover.linear_differential_operator_identity _)); decide))

example (s : F) (c : K) (hs : s ∈ IsFiniteOrbitCover K t 1) : ι c ^ 2 * s * t ^ 2 + 3 * (s - 1) / ι c ∈ IsFiniteOrbitCover K t 3 := by matrix_specialization_of_nonzero_coord

end w_arith.ValueGroupArithmetic
