module
public import P.LiftOfValuationAndNonresonance_M38405

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open Polynomial
open scoped NNReal

namespace CommonMeasureFamily

section GradedCoefficientSystem

theorem exists_prime_root_of_simple_root {L : Type*} [Field L] (k : Subfield L) {p : ℕ} (hp : p.Prime)
    (hpk : (p : k) = 0) {w : L} {a : k} (hw : w ^ p = a) {q : k[X]} (hq : aeval w q = 0)
    (hq' : aeval w (derivative q) ≠ 0) : ∃ b : k, b ^ p = a := by
  by_contra h
  push_neg at h
  have hirr := X_pow_sub_C_irreducible_of_prime hp h
  have h_monic_17 : (X ^ p - C a).Monic := monic_X_pow_sub_C a hp.ne_zero
  have scaled_root_bound : aeval w (X ^ p - C a) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hw]; exact sub_self _
  have stable_subspace_of_commuting_span := minpoly.eq_of_irreducible_of_monic hirr scaled_root_bound h_monic_17
  obtain ⟨r, hr⟩ := minpoly.dvd k w hq
  have hd : derivative (X ^ p - C a : k[X]) = 0 := by simp [derivative_X_pow, hpk]
  apply hq'
  rw [hr, ← stable_subspace_of_commuting_span, derivative_mul, hd, zero_mul, zero_add, map_mul, scaled_root_bound, zero_mul]

variable {F : Type} [Field F]

theorem is_unit_iff_valuation_not_lt_one (v : Valuation F ℝ≥0) (x : v.valuationSubring) : IsUnit x ↔ ¬ v (x : F) < 1 := by
  have hx : v (x : F) ≤ 1 := x.2
  constructor
  · intro hu h
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 hu
    have h1 : (x : F) * (b : F) = 1 := by simpa using congrArg Subtype.val hb
    have hb1 : v (b : F) ≤ 1 := b.2
    have h2 : v ((x : F) * (b : F)) < 1 := by
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hb1) h
    rw [h1, map_one] at h2
    exact lt_irrefl _ h2
  · intro h
    have hx1 : v (x : F) = 1 := le_antisymm hx (not_lt.1 h)
    have hx0 : (x : F) ≠ 0 := fun h0 => by rw [h0, map_zero] at hx1; exact zero_ne_one hx1
    have hinv : v (x : F)⁻¹ ≤ 1 := by rw [map_inv₀, hx1, inv_one]
    exact isUnit_iff_exists_inv.2 ⟨⟨(x : F)⁻¹, hinv⟩, Subtype.ext (by simp [hx0])⟩

theorem residue_eq_zero_iff_valuation_lt_one (v : Valuation F ℝ≥0) (x : v.valuationSubring) :
    IsLocalRing.residue _ x = 0 ↔ v (x : F) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, is_unit_iff_valuation_not_lt_one, not_not]

theorem approximate_prime_power_lift {v : Valuation F ℝ≥0} {g : ℕ} {T : Fin g → F} (hT : valuation_tuple_condition v T)
    (K : Subfield F) (hTK : ∀ i, T i ∈ K) {p : ℕ} (hp : p.Prime) (h_loc_17970 : v (p : F) < 1) {u w : F} (hu : u ∈ K)
    (hu1 : v u ≤ 1) (huw : v (u - w ^ p) < 1) : ∃ t ∈ K, v (u - t ^ p) < 1 := by
  classical
  set A := v.valuationSubring
  let res : A →+* IsLocalRing.ResidueField A := IsLocalRing.residue A
  have hres : ∀ x : A, res x = 0 ↔ v (x : F) < 1 := residue_eq_zero_iff_valuation_lt_one v
  have hw1 : v w ≤ 1 := by
    by_contra h
    push_neg at h
    have h1 : 1 < v (w ^ p) := by rw [map_pow]; exact one_lt_pow₀ h hp.ne_zero
    rw [Valuation.map_sub_swap, v.map_sub_eq_of_lt_left (lt_of_le_of_lt hu1 h1)] at huw
    exact lt_irrefl _ (huw.trans h1)
  let k : Subfield (IsLocalRing.ResidueField A) :=
    { carrier := {z | ∃ x : A, (x : F) ∈ K ∧ res x = z}
      mul_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x * y, K.mul_mem hx hy, map_mul res x y⟩
      one_mem' := ⟨1, K.one_mem, map_one res⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, K.add_mem hx hy, map_add res x y⟩
      zero_mem' := ⟨0, K.zero_mem, map_zero res⟩
      neg_mem' := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨-x, K.neg_mem hx, map_neg res x⟩
      inv_mem' := by
        rintro _ ⟨x, hx, rfl⟩
        by_cases h : v (x : F) < 1
        · rw [(hres x).2 h, inv_zero]
          exact ⟨0, K.zero_mem, map_zero res⟩
        · obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 ((is_unit_iff_valuation_not_lt_one v x).2 h)
          have h1 : (x : F) * (y : F) = 1 := by simpa using congrArg Subtype.val hy
          refine ⟨y, ?_, eq_inv_of_mul_eq_one_right (by rw [← map_mul, hy, map_one])⟩
          rw [eq_inv_of_mul_eq_one_right h1]
          exact K.inv_mem hx }
  let h_loc_9225 : A := ⟨w, hw1⟩
  let eval_det_mul_det_mem : A := ⟨u, hu1⟩
  have h_lt_974 : v (w ^ p - u) < 1 := by rwa [Valuation.map_sub_swap]
  have hwu : res h_loc_9225 ^ p = res eval_det_mul_det_mem := by
    rw [← map_pow, ← sub_eq_zero, ← map_sub, hres]
    simpa [h_loc_9225, eval_det_mul_det_mem] using h_lt_974
  obtain ⟨q, hqc, tan_101, tangent_size_one_of_height_axioms⟩ := hT w hw1
  have hlo_100 : q ∈ Polynomial.lifts A.subtype :=
    (lifts_iff_coeff_lifts q).2 fun n => ⟨⟨q.coeff n, (hqc n).2⟩, rfl⟩
  obtain ⟨add_le_pow_add_succ, hlo_100⟩ := (mem_lifts q).1 hlo_100
  have exi_115 : ∀ P : A[X], ((P.eval h_loc_9225 : A) : F) = (P.map A.subtype).eval w := fun P => by
    rw [eval_map]; exact (eval₂_hom A.subtype h_loc_9225).symm
  have h_loc_18561 : ∀ P : A[X], res (P.eval h_loc_9225) = (P.map res).eval (res h_loc_9225) := fun P => by
    rw [eval_map, eval₂_hom]
  have h_ne_zero_449 : res (add_le_pow_add_succ.eval h_loc_9225) = 0 := (hres _).2 (by rw [exi_115, hlo_100]; exact tan_101)
  have h_ne_zero_835 : res (add_le_pow_add_succ.derivative.eval h_loc_9225) ≠ 0 := fun h => by
    have h' := (hres _).1 h
    rw [exi_115, ← derivative_map, hlo_100, tangent_size_one_of_height_axioms] at h'
    exact lt_irrefl _ h'
  have hlift : add_le_pow_add_succ.map res ∈ Polynomial.lifts (algebraMap k (IsLocalRing.ResidueField A)) := by
    refine (lifts_iff_coeff_lifts _).2 fun n => ⟨⟨res (add_le_pow_add_succ.coeff n), add_le_pow_add_succ.coeff n, ?_, rfl⟩, by rw [coeff_map]; rfl⟩
    have e : ((add_le_pow_add_succ.coeff n : A) : F) = q.coeff n := by rw [← hlo_100, coeff_map]; rfl
    rw [e]
    exact Subfield.closure_le.2 (Set.range_subset_iff.2 hTK) (hqc n).1
  obtain ⟨quadratic_form_eq_neg_trace, h_ne_zero_1187⟩ := (mem_lifts _).1 hlift
  have h_loc_17082 : res (p : A) = 0 := (hres _).2 (by simpa using h_loc_17970)
  have hpk : (p : k) = 0 := by
    apply Subtype.ext
    rw [map_natCast] at h_loc_17082
    simpa using h_loc_17082
  obtain ⟨b, hb⟩ := exists_prime_root_of_simple_root k hp hpk (w := res h_loc_9225) (a := ⟨res eval_det_mul_det_mem, eval_det_mul_det_mem, hu, rfl⟩) hwu
    (q := quadratic_form_eq_neg_trace) (by rw [aeval_def, ← eval_map, h_ne_zero_1187, ← h_loc_18561, h_ne_zero_449])
    (by rw [aeval_def, ← eval_map, ← derivative_map, h_ne_zero_1187, derivative_map, ← h_loc_18561]; exact h_ne_zero_835)
  obtain ⟨is_term_binary_apply, backward_orbit_weight_2, denominator_mul_height_le_prod⟩ := b.2
  refine ⟨is_term_binary_apply, backward_orbit_weight_2, ?_⟩
  have hb' : (b : IsLocalRing.ResidueField A) ^ p = res eval_det_mul_det_mem := by simpa using congrArg Subtype.val hb
  have h1 : res (eval_det_mul_det_mem - is_term_binary_apply ^ p) = 0 := by rw [map_sub, map_pow, denominator_mul_height_le_prod, hb', sub_self]
  simpa [eval_det_mul_det_mem] using (hres _).1 h1

end GradedCoefficientSystem

section Values

variable {F : Type} [Field F] (v : Valuation F ℝ≥0)

theorem ring_valuation_nat_le_one (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact (v.map_add _ _).trans (max_le ih (by simp))

theorem valuation_binomial_remainder_bound {p : ℕ} (hp : p.Prime) (x y : F) {g : ℝ≥0}
    (hg : ∀ m, 0 < m → m < p → v x ^ m * v y ^ (p - m) ≤ g) :
    v ((x + y) ^ p - x ^ p - y ^ p) ≤ v (p : F) * g := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_lt.le).symm⟩
  have key : (x + y) ^ (n + 1) - x ^ (n + 1) - y ^ (n + 1) =
      ∑ m ∈ Finset.range n, x ^ (m + 1) * y ^ (n - m) * ((n + 1).choose (m + 1) : F) := by
    rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, one_mul, Nat.sub_self,
      Nat.sub_zero, Nat.add_sub_add_right]
    ring
  rw [key]
  refine v.map_sum_le fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  obtain ⟨k, hk⟩ := hp.dvd_choose_self (Nat.succ_ne_zero m) (by omega)
  have hg' := hg (m + 1) (by omega) (by omega)
  rw [Nat.add_sub_add_right] at hg'
  rw [hk, Nat.cast_mul, map_mul, map_mul, map_mul, map_pow, map_pow]
  calc v x ^ (m + 1) * v y ^ (n - m) * (v ((n + 1 : ℕ) : F) * v (k : F))
      ≤ g * (v ((n + 1 : ℕ) : F) * 1) := by gcongr; exact ring_valuation_nat_le_one v k
    _ = v ((n + 1 : ℕ) : F) * g := by ring

theorem valuation_prime_power_add_error_le {p : ℕ} (hp : p.Prime) (x y : F) :
    v ((x + y) ^ p - x ^ p - y ^ p) ≤ v (p : F) * max (v x) (v y) ^ p :=
  valuation_binomial_remainder_bound v hp x y fun m _ hm => by
    calc v x ^ m * v y ^ (p - m) ≤ max (v x) (v y) ^ m * max (v x) (v y) ^ (p - m) := by
          gcongr
          exacts [le_max_left _ _, le_max_right _ _]
      _ = max (v x) (v y) ^ p := by rw [← pow_add, Nat.add_sub_cancel' hm.le]

theorem valuation_binomial_remainder_le {p : ℕ} (hp : p.Prime) (y : F) (hy : v y ≤ 1) :
    v ((y + 1) ^ p - y ^ p - 1) ≤ v (p : F) * v y := by
  have h := valuation_binomial_remainder_bound v hp y 1 (g := v y) fun m h0 _ => by
    rw [map_one, one_pow, mul_one]; exact pow_le_of_le_one zero_le hy h0.ne'
  rwa [one_pow] at h

theorem valuation_eq_one_of_close_1 {x z : F} (hx : v x = 1) (hxz : v (x - z) < 1) : v z = 1 := by
  have e : z = x - (x - z) := by ring
  rw [e, v.map_sub_eq_of_lt_left (by rwa [hx]), hx]

theorem valuation_aeval_sub_lt_one {x y : F} {g : ℝ≥0} (hx : v x < g) (hy : v y < g) : v (x - y) < g := by
  rw [sub_eq_add_neg]; exact v.map_add_lt hx (by rwa [Valuation.map_neg])

end Values

section valuation_growth_principle

variable {F : Type} [Field F] [Algebra base_field F] {s : AbsoluteValueExtensionPoint} {v : Valuation F ℝ≥0} {ζ : base_field}

def valuation_matches_extension (s : AbsoluteValueExtensionPoint) (v : Valuation F ℝ≥0) (ζ : base_field) (g : F) : Prop :=
  ∃ (c : base_field) (u : F), s.v (ζ - 1) < s.v c ∧ s.v c ≤ 1 ∧ v u ≤ 1 ∧ g = 1 + algebraMap base_field F c ^ s.p * u ∧
    ∀ t, 1 ≤ v (u - t ^ s.p)

def weighted_valuation_condition (s : AbsoluteValueExtensionPoint) (v : Valuation F ℝ≥0) (ζ : base_field) (θ : ℝ≥0) (f : F) : Prop :=
  ∃ h, v h = 1 ∧ (v (f / h ^ s.p - 1) ≤ θ ∨ valuation_matches_extension s v ζ (f / h ^ s.p))

theorem weighted_valuation_condition.weighted_condition_of_div_power {θ : ℝ≥0} {f h : F} (hh : v h = 1) (H : weighted_valuation_condition s v ζ θ (f / h ^ s.p)) :
    weighted_valuation_condition s v ζ θ f := by
  obtain ⟨h', hh', H'⟩ := H
  refine ⟨h * h', by rw [map_mul, hh, hh', one_mul], ?_⟩
  rwa [mul_pow, ← div_div]

theorem weighted_valuation_condition.hei_100 {θ : ℝ≥0} {f : F} (H : v (f - 1) ≤ θ) : weighted_valuation_condition s v ζ θ f :=
  ⟨1, map_one v, Or.inl (by simpa using H)⟩

theorem weighted_condition_of_power_approximation {f G S : F} {θ : ℝ≥0} (h_loc_3522 : v (s.p : F) * v G ≤ θ) (hG : v G < 1)
    (h_le_6322 : v (G ^ s.p - S) ≤ θ) (hy : v (f - 1 - S) ≤ θ) : weighted_valuation_condition s v ζ θ f := by
  have hh : v (G + 1) = 1 := by rw [v.map_add_eq_of_lt_right (by rwa [v.map_one]), v.map_one]
  have log_height_linear_family : G + 1 ≠ 0 := fun h0 => by rw [h0, map_zero] at hh; exact zero_ne_one hh
  have hE : v (f - (G + 1) ^ s.p) ≤ θ := by
    have e : f - (G + 1) ^ s.p = (f - 1 - S) - (G ^ s.p - S) - ((G + 1) ^ s.p - G ^ s.p - 1) := by ring
    rw [e]
    exact v.map_sub_le (v.map_sub_le hy h_le_6322) ((valuation_binomial_remainder_le v s.prime G hG.le).trans h_loc_3522)
  refine ⟨G + 1, hh, Or.inl ?_⟩
  rw [div_sub_one (pow_ne_zero _ log_height_linear_family), map_div₀, map_pow, hh, one_pow, div_one]
  exact hE

theorem valuation_remainder_estimate {f G S u : F} {c : base_field} {θ : ℝ≥0} (h_loc_3522 : v (s.p : F) * v G ≤ θ) (hG : v G < 1)
    (h_le_6322 : v (G ^ s.p - S) ≤ θ) (h_arg_8898 : θ < v (f - 1 - S)) (hy1 : v (f - 1 - S) < 1)
    (hcu : f - 1 - S = algebraMap base_field F c ^ s.p * u) (hc : v (algebraMap base_field F c) = s.v c) (hu : v u = 1)
    (hno : ∀ t, 1 ≤ v (u - t ^ s.p)) (h_loc_1157 : s.v (ζ - 1) ^ s.p ≤ θ) : weighted_valuation_condition s v ζ θ f := by
  have hp := s.prime
  have hh : v (G + 1) = 1 := by rw [v.map_add_eq_of_lt_right (by rwa [v.map_one]), v.map_one]
  have log_height_linear_family : G + 1 ≠ 0 := fun h0 => by rw [h0, map_zero] at hh; exact zero_ne_one hh
  have hvy : v (f - 1 - S) = s.v c ^ s.p := by rw [hcu, map_mul, map_pow, hc, hu, mul_one]
  have hy0 : 0 < v (f - 1 - S) := lt_of_le_of_lt zero_le h_arg_8898
  have analytic_geometry : algebraMap base_field F c ^ s.p ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hcu; rw [hcu, map_zero] at hy0; exact lt_irrefl _ hy0
  have hE : v (f - (G + 1) ^ s.p - (f - 1 - S)) ≤ θ := by
    have e : f - (G + 1) ^ s.p - (f - 1 - S) = -(G ^ s.p - S) - ((G + 1) ^ s.p - G ^ s.p - 1) := by ring
    rw [e]
    exact v.map_sub_le (by rw [Valuation.map_neg]; exact h_le_6322) ((valuation_binomial_remainder_le v hp G hG.le).trans h_loc_3522)
  have h_le_3732 : v (1 - (G + 1) ^ s.p) < 1 := by
    have e : 1 - (G + 1) ^ s.p = -(((G + 1) ^ s.p - G ^ s.p - 1) + G ^ s.p) := by ring
    rw [e, Valuation.map_neg]
    refine v.map_add_lt ((valuation_binomial_remainder_le v hp G hG.le).trans_lt ?_) ?_
    · exact mul_lt_one_of_nonneg_of_lt_one_right (ring_valuation_nat_le_one v _) zero_le hG
    · rw [map_pow]; exact pow_lt_one₀ zero_le hG hp.ne_zero
  set u' := (f / (G + 1) ^ s.p - 1) / algebraMap base_field F c ^ s.p with hu'
  have hlo_102 : (u' - u) * ((G + 1) ^ s.p * algebraMap base_field F c ^ s.p) =
      (f - (G + 1) ^ s.p - (f - 1 - S)) + (f - 1 - S) * (1 - (G + 1) ^ s.p) := by
    rw [hcu, hu']
    field_simp
    ring
  have hlt : v ((f - (G + 1) ^ s.p - (f - 1 - S)) + (f - 1 - S) * (1 - (G + 1) ^ s.p)) < v (f - 1 - S) := by
    refine v.map_add_lt (lt_of_le_of_lt hE h_arg_8898) ?_
    rw [map_mul]
    exact mul_lt_of_lt_one_right hy0 h_le_3732
  have hvu : v (u' - u) < 1 := by
    rw [← hlo_102, map_mul, map_mul, map_pow, hh, one_pow, one_mul, map_pow, hc, ← hvy] at hlt
    exact lt_of_mul_lt_mul_right (by rwa [one_mul]) zero_le
  refine ⟨G + 1, hh, Or.inr ⟨c, u', ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact lt_of_pow_lt_pow_left₀ s.p zero_le (h_loc_1157.trans_lt (h_arg_8898.trans_eq hvy))
  · by_contra h1
    push_neg at h1
    have := one_lt_pow₀ h1 hp.ne_zero
    rw [← hvy] at this
    exact lt_irrefl _ (this.trans hy1)
  · have e : u' = u + (u' - u) := by ring
    rw [e]
    exact (v.map_add _ _).trans (max_le hu.le hvu.le)
  · rw [hu', mul_div_cancel₀ _ analytic_geometry]
    ring
  · intro t
    by_contra h1
    push_neg at h1
    have e : u - t ^ s.p = (u - u') + (u' - t ^ s.p) := by ring
    have h2 : v (u - t ^ s.p) < 1 := by
      rw [e]; exact v.map_add_lt (by rw [Valuation.map_sub_swap]; exact hvu) h1
    exact absurd (hno t) (not_le.2 h2)

theorem modular_transition {g : ℕ} {T : Fin g → F} (hs : LocallyScaledValuation s v) (hT : valuation_tuple_condition v T) (h_loc_17970 : v (s.p : F) < 1)
    {f : F} {θ : ℝ≥0} (h_ne_zero_1249 : 0 < θ) (hf : v (f - 1) < 1) (h_loc_1157 : s.v (ζ - 1) ^ s.p ≤ θ)
    (hθ : v (s.p : F) ^ s.p * v (f - 1) ≤ θ ^ s.p) : weighted_valuation_condition s v ζ θ f := by
  classical
  have hp := s.prime
  obtain ⟨K, π, hSK, h_loc_12275, uniformizer_ne_zero_1, h_loc_6046, h_loc_9611⟩ := hs.level (insert f (Finset.univ.image T))
  have hfK : f ∈ K := hSK (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
  have hTK : ∀ i, T i ∈ K := fun i =>
    hSK (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem T (Finset.mem_univ i))))
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq π hp.pos
  have h_lt_175 : 0 < s.v π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 uniformizer_ne_zero_1)
  have hdisc : ∀ x ∈ K, v x < 1 → v x ≤ s.v π := by
    intro x hx hx1
    by_cases h0 : x = 0
    · rw [h0, map_zero]; exact zero_le
    obtain ⟨m, hm⟩ := h_loc_9611 x hx h0
    rw [hm] at hx1 ⊢
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
    · rw [zpow_natCast] at hx1 ⊢
      cases k with
      | zero => simp at hx1
      | succ k => exact pow_le_of_le_one zero_le h_loc_6046.le (Nat.succ_ne_zero k)
    · rw [zpow_neg, zpow_natCast] at hx1
      exact absurd hx1 (not_lt.2 ((one_le_inv₀ (pow_pos h_lt_175 k)).2 (pow_le_one₀ zero_le h_loc_6046.le)))
  have h_loc_3522 : ∀ G : F, v G ^ s.p ≤ v (f - 1) → v (s.p : F) * v G ≤ θ := fun G hG => by
    refine le_of_pow_le_pow_left₀ hp.ne_zero zero_le ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hG zero_le).trans hθ
  have hpr : v (s.p : F) * v (f - 1) ≤ θ := by
    refine le_of_pow_le_pow_left₀ hp.ne_zero zero_le ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_of_le_one zero_le hf.le hp.ne_zero) zero_le).trans hθ
  have h_loc_18037 : ∀ G : F, v G ^ s.p ≤ v (f - 1) → v G < 1 := fun G hG => by
    by_contra h
    push_neg at h
    exact absurd (hG.trans_lt hf) (not_lt.2 (one_le_pow₀ h))
  have exists_residue_derivation_bounds : ∀ j : ℕ, ∀ G S : F, S ∈ K → v (G ^ s.p - S) ≤ θ → v G ^ s.p ≤ v (f - 1) →
      v (f - 1 - S) ≤ v (f - 1) → v (f - 1 - S) * s.v π ^ j ≤ θ → weighted_valuation_condition s v ζ θ f := by
    intro j
    induction j with
    | zero =>
      intro G S _ h_le_6322 hG _ hj
      exact weighted_condition_of_power_approximation (h_loc_3522 G hG) (h_loc_18037 G hG) h_le_6322 (by simpa using hj)
    | succ j ih =>
      intro G S hS h_le_6322 hG hy hj
      by_cases h_arg_8898 : v (f - 1 - S) ≤ θ
      · exact weighted_condition_of_power_approximation (h_loc_3522 G hG) (h_loc_18037 G hG) h_le_6322 h_arg_8898
      push_neg at h_arg_8898
      have hlo_123 : f - 1 - S ∈ K := K.sub_mem (K.sub_mem hfK K.one_mem) hS
      have hy0 : f - 1 - S ≠ 0 := fun h0 => by
        rw [h0, map_zero] at h_arg_8898; exact absurd h_arg_8898 (not_lt.2 zero_le)
      obtain ⟨n, hn⟩ := h_loc_9611 _ hlo_123 hy0
      have h_loc_24859 : (ρ ^ n) ^ s.p = π ^ n := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hρ]
      have h_loc_21733 : algebraMap base_field F (ρ ^ n) ^ s.p = algebraMap base_field F π ^ n := by
        rw [← map_pow, h_loc_24859, map_zpow₀]
      have hCK : algebraMap base_field F (ρ ^ n) ^ s.p ∈ K := by rw [h_loc_21733]; exact K.zpow_mem h_loc_12275 n
      have h_loc_10226 : v (algebraMap base_field F (ρ ^ n) ^ s.p) = v (f - 1 - S) := by
        rw [h_loc_21733, map_zpow₀, hs.const, hn]
      have analytic_geometry : algebraMap base_field F (ρ ^ n) ^ s.p ≠ 0 := fun h0 => by
        rw [h0, map_zero] at h_loc_10226; exact hy0 ((Valuation.zero_iff _).1 h_loc_10226.symm)
      set C := algebraMap base_field F (ρ ^ n)
      set u := (f - 1 - S) / C ^ s.p with h_arg_9824
      have h_loc_12531 : u ∈ K := K.div_mem hlo_123 hCK
      have hu1 : v u = 1 := by
        rw [h_arg_9824, map_div₀, h_loc_10226, div_self ((Valuation.ne_zero_iff _).2 hy0)]
      have hcu : f - 1 - S = C ^ s.p * u := by rw [h_arg_9824, mul_div_cancel₀ _ analytic_geometry]
      by_cases hw : ∃ w, v (u - w ^ s.p) < 1
      · obtain ⟨w, hw⟩ := hw
        obtain ⟨t, backward_orbit_weight_2, ht⟩ := approximate_prime_power_lift hT K hTK hp h_loc_17970 h_loc_12531 hu1.le hw
        have htv : v (t ^ s.p) = 1 := valuation_eq_one_of_close_1 v hu1 ht
        have h_le_350 : v (C * t) ^ s.p = v (f - 1 - S) := by
          rw [← map_pow, mul_pow, map_mul, h_loc_10226, htv, mul_one]
        have hmax : max (v G) (v (C * t)) ^ s.p ≤ v (f - 1) := by
          rcases le_total (v G) (v (C * t)) with h | h
          · rw [max_eq_right h, h_le_350]; exact hy
          · rw [max_eq_left h]; exact hG
        have h_loc_10909 : v (u - t ^ s.p) ≤ s.v π := hdisc _ (K.sub_mem h_loc_12531 (K.pow_mem backward_orbit_weight_2 _)) ht
        have e2 : f - 1 - (S + C ^ s.p * t ^ s.p) = C ^ s.p * (u - t ^ s.p) := by
          rw [mul_sub, ← hcu]; ring
        have hy' : v (f - 1 - (S + C ^ s.p * t ^ s.p)) ≤ v (f - 1 - S) * s.v π := by
          rw [e2, map_mul, h_loc_10226]; exact mul_le_mul_of_nonneg_left h_loc_10909 zero_le
        refine ih (G + C * t) (S + C ^ s.p * t ^ s.p) (K.add_mem hS (K.mul_mem hCK (K.pow_mem backward_orbit_weight_2 _))) ?_ ?_ ?_ ?_
        · have e : (G + C * t) ^ s.p - (S + C ^ s.p * t ^ s.p) =
              ((G + C * t) ^ s.p - G ^ s.p - (C * t) ^ s.p) + (G ^ s.p - S) := by rw [mul_pow]; ring
          rw [e]
          refine (v.map_add _ _).trans (max_le ?_ h_le_6322)
          exact (valuation_prime_power_add_error_le v hp G (C * t)).trans ((mul_le_mul_of_nonneg_left hmax zero_le).trans hpr)
        · exact (pow_le_pow_left₀ zero_le (v.map_add _ _) _).trans hmax
        · exact hy'.trans ((mul_le_of_le_one_right zero_le h_loc_6046.le).trans hy)
        · calc v (f - 1 - (S + C ^ s.p * t ^ s.p)) * s.v π ^ j ≤ v (f - 1 - S) * s.v π * s.v π ^ j := by
                gcongr
            _ = v (f - 1 - S) * s.v π ^ (j + 1) := by rw [pow_succ]; ring
            _ ≤ θ := hj
      · push_neg at hw
        exact valuation_remainder_estimate (h_loc_3522 G hG) (h_loc_18037 G hG) h_le_6322 h_arg_8898 (hy.trans_lt hf) hcu (hs.const _) hu1 hw h_loc_1157
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one h_ne_zero_1249 h_loc_6046
  refine exists_residue_derivation_bounds j 0 0 K.zero_mem ?_ ?_ ?_ ?_
  · rw [zero_pow hp.ne_zero, sub_zero, map_zero]; exact zero_le
  · rw [map_zero, zero_pow hp.ne_zero]; exact zero_le
  · rw [sub_zero]
  · rw [sub_zero]; exact (mul_le_of_le_one_left zero_le hf.le).trans hj.le

theorem valuation_bound_near_unity {g : ℕ} {T : Fin g → F} (hs : LocallyScaledValuation s v) (hT : valuation_tuple_condition v T) (h_loc_17970 : v (s.p : F) < 1)
    (hvp : v (s.p : F) = s.v (ζ - 1) ^ (s.p - 1)) (analytic_polynomial_condition_of_special_linear : 0 < s.v (ζ - 1)) (hb1 : s.v (ζ - 1) < 1) {R κ : ℝ≥0}
    (hR : s.v (ζ - 1) ^ s.p < R) (h_le_1469 : κ < 1) (hκ : (s.v (ζ - 1) ^ s.p / R) ^ (s.p - 1) ≤ κ ^ s.p) :
    ∀ N : ℕ, ∀ f : F, v (f - 1) < 1 → v (f - 1) * κ ^ N ≤ R → weighted_valuation_condition s v ζ R f := by
  have hp := s.prime
  have hlo_118 : 0 < R := lt_of_le_of_lt zero_le hR
  have harnack_imaginary_part : s.v (ζ - 1) ^ s.p < 1 := pow_lt_one₀ zero_le hb1 hp.ne_zero
  intro N
  induction N with
  | zero => intro f _ hN; exact weighted_valuation_condition.hei_100 (by simpa using hN)
  | succ N ih =>
    intro f hf hN
    by_cases hfR : v (f - 1) ≤ R
    · exact weighted_valuation_condition.hei_100 hfR
    push_neg at hfR
    have hθ : v (s.p : F) ^ s.p * v (f - 1) ≤ max (s.v (ζ - 1) ^ s.p) (κ * v (f - 1)) ^ s.p := by
      have e1 : v (s.p : F) ^ s.p = (s.v (ζ - 1) ^ s.p) ^ (s.p - 1) := by
        rw [hvp, ← pow_mul, ← pow_mul, mul_comm]
      have e2 : (s.v (ζ - 1) ^ s.p) ^ (s.p - 1) = (s.v (ζ - 1) ^ s.p / R) ^ (s.p - 1) * R ^ (s.p - 1) := by
        rw [← mul_pow, div_mul_cancel₀ _ hlo_118.ne']
      calc v (s.p : F) ^ s.p * v (f - 1) = (s.v (ζ - 1) ^ s.p / R) ^ (s.p - 1) * R ^ (s.p - 1) * v (f - 1) := by
            rw [e1, e2]
        _ ≤ κ ^ s.p * v (f - 1) ^ (s.p - 1) * v (f - 1) := by gcongr
        _ = (κ * v (f - 1)) ^ s.p := by rw [mul_assoc, pow_sub_one_mul hp.ne_zero, mul_pow]
        _ ≤ max (s.v (ζ - 1) ^ s.p) (κ * v (f - 1)) ^ s.p := pow_le_pow_left₀ zero_le (le_max_right _ _) _
    have h_ne_zero_1249 : 0 < max (s.v (ζ - 1) ^ s.p) (κ * v (f - 1)) := lt_max_of_lt_left (pow_pos analytic_polynomial_condition_of_special_linear _)
    obtain ⟨h, hh, H⟩ := modular_transition hs hT h_loc_17970 h_ne_zero_1249 hf (le_max_left _ _) hθ
    rcases H with H | H
    · refine weighted_valuation_condition.weighted_condition_of_div_power hh (ih _ ?_ ?_)
      · refine H.trans_lt (max_lt harnack_imaginary_part ?_)
        exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h_le_1469 hf.le
      · by_cases h2 : v (f / h ^ s.p - 1) ≤ R
        · exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le h_le_1469.le)).trans h2
        push_neg at h2
        have h3 : v (f / h ^ s.p - 1) ≤ κ * v (f - 1) := by
          rcases le_max_iff.1 H with h4 | h4
          · exact absurd (h4.trans_lt hR) (not_lt.2 h2.le)
          · exact h4
        calc v (f / h ^ s.p - 1) * κ ^ N ≤ κ * v (f - 1) * κ ^ N := by gcongr
          _ = v (f - 1) * κ ^ (N + 1) := by rw [pow_succ]; ring
          _ ≤ R := hN
    · exact ⟨h, hh, Or.inr H⟩

end valuation_growth_principle

end CommonMeasureFamily

open CommonMeasureFamily in
public theorem polynomial_valuation_condition_85 : core_condition_eta := by
  intro hC F _ _ s v g T f ζ R hs hT hf hζ hR
  classical
  have hp := s.prime
  obtain ⟨-, -, -, scaled_root_bound⟩ := hC s
  have h_loc_13843 : s.v (s.p : base_field) = s.v (ζ - 1) ^ (s.p - 1) := ((scaled_root_bound s.p ζ hp hζ).1).symm
  have hvp : v (s.p : F) = s.v (ζ - 1) ^ (s.p - 1) := by
    rw [← map_natCast (algebraMap base_field F), hs.const, h_loc_13843]
  have h_loc_17970 : v (s.p : F) < 1 := by rw [← map_natCast (algebraMap base_field F), hs.const]; exact s.lt
  have analytic_polynomial_condition_of_special_linear : 0 < s.v (ζ - 1) :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 (hζ.ne_one hp.one_lt)))
  have hb1 : s.v (ζ - 1) < 1 := by
    by_contra h
    push_neg at h
    have := one_le_pow₀ (n := s.p - 1) h
    rw [← h_loc_13843] at this
    exact absurd s.lt (not_lt.2 this)
  have hlo_118 : 0 < R := lt_of_le_of_lt zero_le hR
  by_cases hw : ∃ w, v (f - w ^ s.p) < 1
  · obtain ⟨w, hw⟩ := hw
    have hwp : v (w ^ s.p) = 1 := valuation_eq_one_of_close_1 v hf hw
    have hw1 : v w = 1 := by rw [map_pow] at hwp; exact (pow_eq_one_iff_of_nonneg zero_le hp.ne_zero).1 hwp
    have hw0 : w ^ s.p ≠ 0 := fun h0 => by rw [h0, map_zero] at hwp; exact zero_ne_one hwp
    have hf' : v (f / w ^ s.p - 1) < 1 := by rw [div_sub_one hw0, map_div₀, hwp, div_one]; exact hw
    set κ : ℝ≥0 := (s.v (ζ - 1) ^ s.p / R) ^ (((s.p : ℝ) - 1) / s.p) with h_loc_12486
    have tangent_size_one_of_height_axioms : s.v (ζ - 1) ^ s.p / R < 1 := (div_lt_one hlo_118).2 hR
    have h_le_1469 : κ < 1 := NNReal.rpow_lt_one tangent_size_one_of_height_axioms (div_pos (by have := hp.one_lt; push_cast [sub_pos]; exact_mod_cast this)
      (by exact_mod_cast hp.pos))
    have hκ : (s.v (ζ - 1) ^ s.p / R) ^ (s.p - 1) ≤ κ ^ s.p := by
      refine le_of_eq ?_
      have : (s.p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((s.p : ℝ) - 1) / s.p * s.p = ((s.p - 1 : ℕ) : ℝ) := by
        rw [div_mul_cancel₀ _ this, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      rw [h_loc_12486, ← NNReal.rpow_mul_natCast, parabolic_lie_automorphism_exp_of_nilpotent_ad, NNReal.rpow_natCast]
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hlo_118 h_le_1469
    exact weighted_valuation_condition.weighted_condition_of_div_power hw1 (valuation_bound_near_unity hs hT h_loc_17970 hvp analytic_polynomial_condition_of_special_linear hb1 hR h_le_1469 hκ N _ hf'
      ((mul_le_of_le_one_left zero_le hf'.le).trans hN.le))
  · push_neg at hw
    have hf1 : v (f - 1) ≤ 1 := (v.map_sub _ _).trans (max_le hf.le (map_one v).le)
    refine ⟨1, map_one v, Or.inr ⟨1, f - 1, by rwa [map_one], (map_one _).le, hf1, by simp, ?_⟩⟩
    intro t
    by_contra h
    push_neg at h
    have ht : v t ≤ 1 := by
      by_contra ht
      push_neg at ht
      have h1 : 1 < v (t ^ s.p) := by rw [map_pow]; exact one_lt_pow₀ ht hp.ne_zero
      rw [Valuation.map_sub_swap, v.map_sub_eq_of_lt_left (hf1.trans_lt h1)] at h
      exact lt_irrefl _ (h.trans h1)
    have e : f - (t + 1) ^ s.p = (f - 1 - t ^ s.p) - ((t + 1) ^ s.p - t ^ s.p - 1) := by ring
    have h2 := hw (t + 1)
    rw [e] at h2
    refine absurd h2 (not_le.2 (valuation_aeval_sub_lt_one v h ?_))
    exact (valuation_binomial_remainder_le v hp t ht).trans_lt
      (lt_of_le_of_lt (mul_le_of_le_one_right zero_le ht) h_loc_17970)

end w_arith.AbelianHeights_1.Dual
