import Mathlib
import P.SquareCornerBounds_M61624
import P.SeparatingCoordinatesMono_M04725

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix
open L (SurjectiveParabolicLieEndomorphism)

section h_arg_11304
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K]

theorem eq_zero_of_annihilates_brackets_1 (hk : (scaled_mul_mem_filtration L K).det ≠ 0) {M : transform_compatible n K} (hM : ∀ x y, M *ᵥ (ad L K x *ᵥ y) = 0) : M = 0 := by
  let D : Submodule K (complex_coordinate_condition n K) := Submodule.span K (Set.range fun p : complex_coordinate_condition n K × complex_coordinate_condition n K => ad L K p.1 *ᵥ p.2)
  have hD : D = ⊤ := by
    by_contra eva_108
    obtain ⟨f, eq_zero_of_rat_mul_integral, h_loc_4093⟩ := D.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 eva_108)
    let w : complex_coordinate_condition n K := fun i => f (Pi.single i 1)
    have hfw : ∀ v, f v = w ⬝ᵥ v := fun v => by
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp only [map_sum, map_smul, smul_eq_mul, dotProduct, w]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hu := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hk)
    let a : complex_coordinate_condition n K := (scaled_mul_mem_filtration L K)⁻¹ *ᵥ w
    have hka : scaled_mul_mem_filtration L K *ᵥ a = w := by
      simp only [a]; rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hk), one_mulVec]
    have haf : ∀ v, a ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ v = f v := fun v => by
      rw [finite_scale_index.L.scaled_pairing_comm, hfw, dotProduct_comm, hka]
    have h_loc_2977 : ∀ x y, a ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ (ad L K x *ᵥ y) = 0 := fun x y => by
      rw [haf]; exact h_loc_4093 (Submodule.subset_span ⟨(x, y), rfl⟩)
    have hxa : ∀ x, ad L K x *ᵥ a = 0 := fun x => by
      apply eq_zero_of_mulVec_eq_zero hk
      funext i
      have := finite_scale_index.L.ad_skew_adjoint (L := L) x a (Pi.single i 1)
      rw [h_loc_2977, neg_zero, finite_scale_index.L.scaled_pairing_comm] at this
      simpa [single_dotProduct] using this
    have h_loc_12058 : ad L K a = 0 := eq_of_mul_vec_eq fun y => by rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap, hxa, neg_zero, zero_mulVec]
    have ha0 : a = 0 := by
      apply eq_zero_of_mulVec_eq_zero hk
      funext i
      have := finite_scale_index.L.dot_killing_mul_vec_eq_trace_2 (L := L) (Pi.single i 1) a
      rw [h_loc_12058, mul_zero, trace_zero, single_dotProduct, one_mul] at this
      simpa using this
    apply eq_zero_of_rat_mul_integral
    refine LinearMap.ext fun v => ?_
    rw [← haf, ha0, zero_dotProduct]; rfl
  have hle : D ≤ LinearMap.ker M.mulVecLin := Submodule.span_le.2 fun _ ⟨p, hp⟩ => by
    rw [← hp]; simp [hM]
  apply eq_of_mul_vec_eq
  intro y
  have : y ∈ LinearMap.ker M.mulVecLin := hle (hD ▸ Submodule.mem_top)
  simpa using this

theorem common_denominators_commute (hk : (scaled_mul_mem_filtration L K).det ≠ 0) {z z' : transform_compatible n K} (hz : z ∈ exists_common_valuation_denominator L K) (hz' : z' ∈ exists_common_valuation_denominator L K) :
    z * z' = z' * z := by
  have bounded_integral_weighted_coeff : ∀ x, z * ad L K x = ad L K x * z := hz
  have h_ne_zero_473 : ∀ x, z' * ad L K x = ad L K x * z' := hz'
  have : z * z' - z' * z = 0 := eq_zero_of_annihilates_brackets_1 hk fun x y => by
    have e1 : z' *ᵥ (ad L K x *ᵥ y) = ad L K (z' *ᵥ x) *ᵥ y := by rw [mulVec_mulVec, ← ad_mul_vec_eq_mul_ad hz']
    have e2 : z *ᵥ (ad L K (z' *ᵥ x) *ᵥ y) = ad L K (z' *ᵥ x) *ᵥ (z *ᵥ y) := by
      rw [mulVec_mulVec, bounded_integral_weighted_coeff, ← mulVec_mulVec]
    have spe_100 : z *ᵥ (ad L K x *ᵥ y) = ad L K x *ᵥ (z *ᵥ y) := by rw [mulVec_mulVec, bounded_integral_weighted_coeff, ← mulVec_mulVec]
    have finite_prime_condition_of_max_valuation_diff : z' *ᵥ (ad L K x *ᵥ (z *ᵥ y)) = ad L K (z' *ᵥ x) *ᵥ (z *ᵥ y) := by rw [mulVec_mulVec, ← ad_mul_vec_eq_mul_ad hz']
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, sub_self]
  exact sub_eq_zero.1 this

theorem mem_weight_neg_iff {h y : complex_coordinate_condition n K} {i : ℤ} : y ∈ wt L (-h) i ↔ y ∈ wt L h (-i) := by
  rw [mem_weight_iff_ad_mul_vec, mem_weight_iff_ad_mul_vec, finite_scale_index.L.ad_neg_2, neg_mulVec, neg_eq_iff_eq_neg, ← neg_smul]; push_cast; rfl

theorem integral_realization_neg {c : ℕ} {h : complex_coordinate_condition n K} (hz : IntegralMatrixRealization L c h) : IntegralMatrixRealization L c (-h) := by
  unfold IntegralMatrixRealization at *
  refine eq_top_iff.2 (hz ▸ iSup₂_le fun i hi y hy => ?_)
  have hi' : -i ∈ Set.Icc (-c : ℤ) c := ⟨by linarith [hi.2], by linarith [hi.1]⟩
  exact (le_iSup₂ (f := fun j (_ : j ∈ Set.Icc (-c : ℤ) c) => wt L (-h) j) (-i) hi') (mem_weight_neg_iff.2 (by simpa using hy))

variable [CharZero K]
theorem exp_mul_eq_of_mul_eq_zero {N P : transform_compatible n K} (hN : IsNilpotent N) (h : N * P = 0) : IsNilpotent.exp N * P = P := by
  unfold IsNilpotent.exp
  rw [Finset.sum_mul, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [smul_mul_assoc, pow_succ, mul_assoc, h, mul_zero, smul_zero]
  · intro h0
    have h1 : nilpotencyClass N = 0 := by simpa using h0
    have : (1 : transform_compatible n K) = 0 := by simpa [h1] using pow_nilpotencyClass hN
    simp [show P = 0 by rw [← one_mul P, this, zero_mul]]

theorem mul_exp_eq_of_mul_eq_zero {N P : transform_compatible n K} (hN : IsNilpotent N) (h : P * N = 0) : P * IsNilpotent.exp N = P := by
  unfold IsNilpotent.exp
  rw [Finset.mul_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [mul_smul_comm, pow_succ', ← mul_assoc, h, zero_mul, smul_zero]
  · intro h0
    have h1 : nilpotencyClass N = 0 := by simpa using h0
    have : (1 : transform_compatible n K) = 0 := by simpa [h1] using pow_nilpotencyClass hN
    simp [show P = 0 by rw [← one_mul P, this, zero_mul]]

theorem invariant_submodule_of_matrix {A p : transform_compatible n K} (hp : p ∈ Algebra.adjoin ℚ {A}) (S : Submodule K (complex_coordinate_condition n K))
    (hS : ∀ z ∈ S, A *ᵥ z ∈ S) : ∀ z ∈ S, p *ᵥ z ∈ S := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff] at hx; subst hx; exact hS
  | algebraMap r =>
    intro z hz; rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact S.smul_of_tower_mem r hz
  | add x y _ _ hx hy => intro z hz; rw [add_mulVec]; exact S.add_mem (hx z hz) (hy z hz)
  | mul x y _ _ hx hy => intro z hz; rw [← mulVec_mulVec]; exact hx _ (hy z hz)

end h_arg_11304

section h_arg_9803
variable {R : Type} [Ring R]
theorem corner_extension_mul_inverse {g g' e : R} (h1 : g * g' = 1) (h4 : e * g' = g' * e) (h5 : e * e = e) :
    (g * e + (1 - e)) * (g' * e + (1 - e)) = 1 := by
  linear_combination (norm := noncomm_ring) g * h4 * e + h1 * e * e + h5 + h5 - g * h5 - g' * h5 - h4 * e
theorem idempotent_extension_intertwines {g g' e A : R} (h1 : g' * g = 1) (h2 : e * A = A * e) (h3 : e * g = g * e) (h4 : e * g' = g' * e)
    (h5 : e * e = e) : (g * e + (1 - e)) * A = (g * e * A * g' + (1 - e) * A) * (g * e + (1 - e)) := by
  linear_combination (norm := noncomm_ring) g * h2 - g * e * A * h1 * e - g * h2 * e - g * A * h5 - g * e * A * h4 +
    g * A * h5 * g' - g * h2 * (1 - e) * g' + A * g * h5 + A * h3 * e + h2 * g * e - A * h5 - h2 * e
theorem commute_idempotent_extension {g e z : R} (h_mem_2380 : z * g = g * z) (h_le_5623 : z * e = e * z) :
    z * (g * e + (1 - e)) = (g * e + (1 - e)) * z := by
  linear_combination (norm := noncomm_ring) h_mem_2380 * e + g * h_le_5623 - h_le_5623
end h_arg_9803

section h_arg_7393
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}
  (d : LocalMatrixAlgebraData L l c a β B δ w t)

theorem mem_range_iff_fixed {y : complex_coordinate_condition n ℚ_[l]} : y ∈ LinearMap.range d.e.mulVecLin ↔ d.e *ᵥ y = y := by
  constructor
  · rintro ⟨z, rfl⟩; simp only [Matrix.mulVecLin_apply]; rw [mulVec_mulVec, d.ty.1.clear_denominators_of_polynomial_relation.1]
  · intro h; exact ⟨y, by simpa using h⟩

theorem range_is_lie_subalgebra : Lie.Sub L (LinearMap.range d.e.mulVecLin) := fun x hx y hy => by
  rw [mem_range_iff_fixed] at hx hy ⊢
  show d.e *ᵥ (ad L ℚ_[l] x *ᵥ y) = ad L ℚ_[l] x *ᵥ y
  rw [mulVec_mulVec, ← (d.ty.1.clear_denominators_of_polynomial_relation.2.2 x hx).1, ← mulVec_mulVec, hy]

theorem adjoint_faithful_on_projection_range : ∀ a ∈ LinearMap.range d.e.mulVecLin,
    (∀ y ∈ LinearMap.range d.e.mulVecLin, ad L ℚ_[l] a *ᵥ y = 0) → a = 0 := fun a ha h => by
  rw [mem_range_iff_fixed] at ha
  refine (d.ty.1.clear_denominators_of_polynomial_relation.2.2 a ha).2 (eq_of_mul_vec_eq fun z => ?_)
  rw [← mulVec_mulVec, zero_mulVec]; exact h _ ⟨z, rfl⟩

theorem fixed_by_larger_projection {y : complex_coordinate_condition n ℚ_[l]} (hy : d.e *ᵥ y = y) : d.e₁ *ᵥ y = y := by
  rw [← hy, mulVec_mulVec, d.cut.2.2.1]

theorem ad_mul_complement_eq_zero {y : complex_coordinate_condition n ℚ_[l]} (hy : d.e *ᵥ y = y) :
    ad L ℚ_[l] y * (1 - d.e₁) = 0 ∧ (1 - d.e₁) * ad L ℚ_[l] y = 0 := by
  have h1 : ad L ℚ_[l] y = d.e₁ * ad L ℚ_[l] y := by
    conv_lhs => rw [← fixed_by_larger_projection d hy]
    exact ad_mul_vec_eq_mul_ad d.cut.1 y
  have hc : d.e₁ * ad L ℚ_[l] y = ad L ℚ_[l] y * d.e₁ := d.cut.1 y
  exact ⟨by rw [mul_sub, mul_one, ← hc, ← h1, sub_self], by rw [sub_mul, one_mul, ← h1, sub_self]⟩

theorem fixes_complement_of_product_equations {y : complex_coordinate_condition n ℚ_[l]} {g : rational_transform_condition_1 n l} (hy : d.e *ᵥ y = y) (hg : determinant_product_equations L y g) :
    g.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * g.1 = 1 - d.e₁ := by
  rw [hg.2]; exact ⟨exp_mul_eq_of_mul_eq_zero hg.1 (ad_mul_complement_eq_zero d hy).1, mul_exp_eq_of_mul_eq_zero hg.1 (ad_mul_complement_eq_zero d hy).2⟩

theorem prod_fixes_complement (s : List (rational_transform_condition_1 n l))
    (hs : ∀ g ∈ s, g.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * g.1 = 1 - d.e₁) :
    s.prod.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * s.prod.1 = 1 - d.e₁ := by
  induction s with
  | nil => simp
  | cons g s ih =>
    have hg := hs g (by simp)
    have ih' := ih fun x hx => hs x (List.mem_cons_of_mem _ hx)
    refine ⟨?_, ?_⟩
    · rw [List.prod_cons, Units.val_mul, mul_assoc, ih'.1, hg.1]
    · rw [List.prod_cons, Units.val_mul, ← mul_assoc, hg.2, ih'.2]

theorem fixes_complement_idempotent {c' : ℕ} {h : complex_coordinate_condition n ℚ_[l]} {r : ℝ} {u : rational_transform_condition_1 n l}
    (hu : PeriodIsogenyData L (exists_homogeneous_polynomial_over_algebra l) c' (LinearMap.range d.e.mulVecLin) h r u) :
    u.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * u.1 = 1 - d.e₁ := by
  obtain ⟨s, -, rfl, hs⟩ := hu
  exact prod_fixes_complement d s fun g hg => by
    obtain ⟨y, hy, -, hex⟩ := hs g hg
    exact fixes_complement_of_product_equations d ((mem_range_iff_fixed d).1 (Submodule.mem_inf.1 hy).1) hex

theorem determinant_equations_unique {y : complex_coordinate_condition n ℚ_[l]} {g g' : rational_transform_condition_1 n l} (h1 : determinant_product_equations L y g) (h2 : determinant_product_equations L y g') : g = g' :=
  Units.ext (h1.2.trans h2.2.symm)

theorem exists_conjugate_range_realization (hconj : ∀ y g (k : rational_transform_condition_1 n l), determinant_product_equations L y g → SurjectiveParabolicLieEndomorphism L k.1 → determinant_product_equations L (k.1 *ᵥ y) (k * g * k⁻¹))
    {c' : ℕ} {h : complex_coordinate_condition n ℚ_[l]} {r : ℝ} {u : rational_transform_condition_1 n l}
    (hu : PeriodIsogenyData L (exists_homogeneous_polynomial_over_algebra l) c' (LinearMap.range d.e.mulVecLin) h r u) : w * u = u * w := by
  have hwG := (commutes_with_element_and_inverse d.ww.1).1.1
  obtain ⟨s, -, rfl, hs⟩ := hu
  have hlo_119 : ∀ g ∈ s, w * g = g * w := fun g hg => by
    obtain ⟨y, hy, -, hex⟩ := hs g hg
    have hwy : w.1 *ᵥ y = y := by
      rw [← (mem_range_iff_fixed d).1 (Submodule.mem_inf.1 hy).1, mulVec_mulVec, d.ww.2.1]
    have h3 := hconj y g w hex hwG
    rw [hwy] at h3
    have := determinant_equations_unique h3 hex
    calc w * g = w * g * w⁻¹ * w := by group
      _ = g * w := by rw [this]
  clear hs
  induction s with
  | nil => simp
  | cons g s ih =>
    have ih' := ih fun x hx => hlo_119 x (List.mem_cons_of_mem _ hx)
    calc w * (g :: s).prod = (w * g) * s.prod := by rw [List.prod_cons, mul_assoc]
      _ = g * (w * s.prod) := by rw [hlo_119 g (by simp), mul_assoc]
      _ = g * (s.prod * w) := by rw [ih']
      _ = (g :: s).prod * w := by rw [List.prod_cons, mul_assoc]

end h_arg_7393

section h_arg_361
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] {v : Val K}

theorem unit_bound_of_sub_one_bound {M : transform_compatible n K} {ε : ℝ} (h : SeparatingLevelCoordinates v ε (M - 1)) (hε : ε ≤ 1) : SeparatingLevelCoordinates v 1 M := by
  have := SeparatingLevelCoordinates.add (separating_coordinates_mono_1 h hε) (separating_identity (v := v))
  simpa using this

theorem product_error_le_max {A B : transform_compatible n K} {ε ε' : ℝ} (hA : SeparatingLevelCoordinates v 1 A) (hB : SeparatingLevelCoordinates v ε (B - 1)) (hA' : SeparatingLevelCoordinates v ε' (A - 1))
    (hε : 0 ≤ ε) (hε' : 0 ≤ ε') : SeparatingLevelCoordinates v (max ε ε') (A * B - 1) := by
  have e : A * B - 1 = A * (B - 1) + (A - 1) := by noncomm_ring
  rw [e]
  exact SeparatingLevelCoordinates.add (separating_coordinates_mono_1 (by simpa using hA.mul hB zero_le_one hε) (le_max_left _ _)) (separating_coordinates_mono_1 hA' (le_max_right _ _))

theorem level_bounds_element_and_inverse {r : ℝ} {g : GL (Fin n) K} (h : g ∈ bounded_linear_family L v r) : SeparatingLevelCoordinates v |r| (g.1 - 1) ∧ SeparatingLevelCoordinates v |r| (g⁻¹.1 - 1) := by
  obtain ⟨-, h2⟩ := Subgroup.mem_inf.1 h
  have b := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨b.1.2, b.2.2⟩

theorem mem_bounded_family_of_inverse_bounds {r : ℝ} {g : GL (Fin n) K} (hG : g ∈ G L K) (h1 : SeparatingLevelCoordinates v 1 g.1) (h2 : SeparatingLevelCoordinates v 1 g⁻¹.1)
    (h3 : SeparatingLevelCoordinates v |r| (g.1 - 1)) (h4 : SeparatingLevelCoordinates v |r| (g⁻¹.1 - 1)) : g ∈ bounded_linear_family L v r :=
  Subgroup.mem_inf.2 ⟨hG, (Submonoid.mem_units_iff _ _).2 ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩⟩

theorem arithmetic_family_approximation {h : complex_coordinate_condition n K} {r : ℝ} {g : GL (Fin n) K} (h1 : SeparatingLevelCoordinates v 1 g.1) (h2 : SeparatingLevelCoordinates v 1 g⁻¹.1)
    (a1 : ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → Ari_100 v s x → ∃ y ∈ lo L h i, Ari_100 v s y ∧ Ari_100 v (|r| * s) (g.1 *ᵥ x - y))
    (a2 : ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → Ari_100 v s x → ∃ y ∈ lo L h i, Ari_100 v s y ∧ Ari_100 v (|r| * s) (g⁻¹.1 *ᵥ x - y)) :
    g ∈ preserves_product_and_polynomial L v h r := (Submonoid.mem_units_iff _ _).2 ⟨⟨h1, a1⟩, ⟨h2, a2⟩⟩

theorem exists_approximate_linear_solution {h : complex_coordinate_condition n K} {M : transform_compatible n K} {i : ℤ} {x y : complex_coordinate_condition n K} {s ε : ℝ} (hM : SeparatingLevelCoordinates v 1 M) (hs : 0 ≤ s)
    (hx : Ari_100 v s x) (hy : y ∈ lo L h i) (he : Ari_100 v (ε * s) (M *ᵥ x - y)) (hε : ε ≤ 1) (hε0 : 0 ≤ ε) :
    ∃ y ∈ lo L h i, Ari_100 v s y ∧ Ari_100 v (ε * s) (M *ᵥ x - y) := by
  refine ⟨y, hy, ?_, he⟩
  have h1 : Ari_100 v s (M *ᵥ x) := by simpa using hM.exi_110 hx zero_le_one hs
  have h2 : Ari_100 v s (M *ᵥ x - y) := arithmetic_function_family_mono_1 he (by nlinarith)
  have := arithmetic_function_sub h1 h2
  simpa using this

theorem mul_vec_mem_weight_1 {g g' : transform_compatible n K} (hg : SurjectiveParabolicLieEndomorphism L g) {h y : complex_coordinate_condition n K} {i : ℤ} (hy : y ∈ wt L h i) :
    g *ᵥ y ∈ wt L (g *ᵥ h) i := by
  rw [mem_weight_iff_ad_mul_vec] at *
  rw [mulVec_mulVec, ← hg, ← mulVec_mulVec, hy, mulVec_smul]

theorem mul_vec_mem_transformed_level {g : transform_compatible n K} (hg : SurjectiveParabolicLieEndomorphism L g) {h y : complex_coordinate_condition n K} {i : ℤ} (hy : y ∈ lo L h i) :
    g *ᵥ y ∈ lo L (g *ᵥ h) i := by
  have : lo L h i ≤ (lo L (g *ᵥ h) i).comap g.mulVecLin := iSup₂_le fun j hj z hz => by
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
    exact weight_mem_lower_filtration hj (mul_vec_mem_weight_1 (g' := g) hg hz)
  exact this hy

theorem integral_realization_stable_under_action {c : ℕ} {g : GL (Fin n) K} (hg : SurjectiveParabolicLieEndomorphism L g.1) {h : complex_coordinate_condition n K} (hz : IntegralMatrixRealization L c h) : IntegralMatrixRealization L c (g.1 *ᵥ h) := by
  unfold IntegralMatrixRealization at *
  refine eq_top_iff.2 fun z _ => ?_
  have hle : (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L h i) ≤ (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L (g.1 *ᵥ h) i).comap g.1.mulVecLin :=
    iSup₂_le fun i hi y hy => by
      simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
      exact (le_iSup₂ (f := fun j (_ : j ∈ Set.Icc (-c : ℤ) c) => wt L (g.1 *ᵥ h) j) i hi) (mul_vec_mem_weight_1 (g' := g.1) hg hy)
  have := hle (by rw [hz]; exact Submodule.mem_top (x := g⁻¹.1 *ᵥ z))
  simpa [Submodule.mem_comap, mulVec_mulVec] using this

end h_arg_361

section h_arg_5076
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}
  (d : LocalMatrixAlgebraData L l c a β B δ w t)

include d in
theorem det_killing_form_ne_zero : (scaled_mul_mem_filtration L ℚ_[l]).det ≠ 0 := by
  intro h0
  have := d.ok.1.2
  rw [h0, mul_zero, AbsoluteValue.map_zero, mul_zero] at this
  exact absurd this (by norm_num)

include d in
theorem prime_ne_three_of_beta_eq_zero (h0 : β = 0) : l ≠ 3 := by
  rintro rfl
  have h := d.ok.1.2
  have hc : n + 2 ≤ c := d.ok.1.1
  rw [h0, pow_zero, one_mul] at h
  have e : (scaled_mul_mem_filtration L ℚ_[3]).det = (((scaled_mul_mem_filtration L ℤ).det : ℤ) : ℚ_[3]) := (Int.cast_det (scaled_mul_mem_filtration L ℤ)).symm
  have e2 : ((2 * c).factorial : ℚ_[3]) * (scaled_mul_mem_filtration L ℚ_[3]).det = ((((2 * c).factorial : ℤ) * (scaled_mul_mem_filtration L ℤ).det : ℤ) : ℚ_[3]) := by
    rw [e]; push_cast; ring
  have hd : ((3 : ℕ) : ℤ) ∣ ((2 * c).factorial : ℤ) * (scaled_mul_mem_filtration L ℤ).det :=
    Dvd.dvd.mul_right (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (by norm_num) (by omega))) _
  have hlt := (Padic.norm_intCast_lt_one_iff (p := 3)).2 hd
  change (1 : ℝ) ≤ ‖((2 * c).factorial : ℚ_[3]) * (scaled_mul_mem_filtration L ℚ_[3]).det‖ at h
  rw [e2] at h
  linarith

theorem padic_norm_three_bounds : (l : ℝ)⁻¹ ≤ ‖(3 : ℚ_[l])‖ ∧ ‖(3 : ℚ_[l])‖ ≤ 1 := by
  have hl := (Fact.out : l.Prime)
  have h3 : (3 : ℚ_[l]) = ((3 : ℕ) : ℚ_[l]) := by norm_num
  by_cases e : l = 3
  · subst e; rw [h3, Padic.norm_p]; constructor
    · push_cast; rfl
    · norm_num
  · have : ‖(3 : ℚ_[l])‖ = 1 := by
      rw [h3, Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd hl]
      intro hd
      rcases (Nat.prime_three.eq_one_or_self_of_dvd _ hd) with h | h
      · exact hl.one_lt.ne' h
      · exact e h
    rw [this]
    exact ⟨inv_le_one_of_one_le₀ one_le_prime_parameter_1, le_rfl⟩

include d in
theorem prime_power_ratio_le_padic_norm (D C : ℕ) (hC : D + 1 ≤ C) : ((l : ℝ) ^ β) ^ D / (l : ℝ) ^ (C * β) ≤ ‖(3 : ℚ_[l])‖ := by
  have hlo_200 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  rcases Nat.eq_zero_or_pos β with h0 | hβ
  · subst h0
    have : ‖(3 : ℚ_[l])‖ = 1 := by
      have e := prime_ne_three_of_beta_eq_zero d rfl
      have hl := (Fact.out : l.Prime)
      have h3 : (3 : ℚ_[l]) = ((3 : ℕ) : ℚ_[l]) := by norm_num
      rw [h3, Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd hl]
      intro hd
      rcases (Nat.prime_three.eq_one_or_self_of_dvd _ hd) with h | h
      · exact hl.one_lt.ne' h
      · exact e h
    simp [this]
  · refine le_trans ?_ (padic_norm_three_bounds (l := l)).1
    rw [div_le_iff₀ (pow_pos hlo_200 _), le_inv_mul_iff₀ hlo_200]
    calc (l : ℝ) * ((l : ℝ) ^ β) ^ D ≤ (l : ℝ) ^ β * ((l : ℝ) ^ β) ^ D := by
          gcongr; exact le_self_pow₀ one_le_prime_parameter_1 (by omega)
      _ = (l : ℝ) ^ ((D + 1) * β) := by ring
      _ ≤ (l : ℝ) ^ (C * β) := pow_le_pow_right₀ one_le_prime_parameter_1 (by nlinarith)

theorem exists_small_local_approximation {C : ℕ} {k : rational_transform_condition_1 n l} (hk : k ∈ d.P C) : k ∈ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ (C * β))⁻¹ ∧
    k ∈ smooth_mollifier_commutator_deriv_bound {d.e, w.1} ∧ k ∈ projection_sum_smul_eq_self (d.x - d.e *ᵥ d.x) ∧ k ∈ preserves_product_and_polynomial L (exists_homogeneous_polynomial_over_algebra l) d.h ((l : ℝ) ^ (a + C * β))⁻¹ ∧
    k ∈ preserves_product_and_polynomial L (exists_homogeneous_polynomial_over_algebra l) d.h' ((l : ℝ) ^ (a + C * β))⁻¹ := by
  simp only [LocalMatrixAlgebraData.P, Subgroup.mem_inf] at hk
  exact ⟨hk.1.1.1.1, hk.1.1.1.2, hk.1.1.2, hk.1.2, hk.2⟩

end h_arg_5076

section h_arg_13023
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K]

theorem ad_commute_of_bracket_zero {a b : complex_coordinate_condition n K} (h : ad L K a *ᵥ b = 0) : ad L K a * ad L K b = ad L K b * ad L K a := by
  have := finite_scale_index.L.ad_mul_vec_eq_commutator (L := L) a b
  rw [h, finite_scale_index.L.ad_zero_2] at this
  exact sub_eq_zero.1 this.symm

theorem projection_mem_weight {c : ℕ} {h : complex_coordinate_condition n K} (hz : IntegralMatrixRealization L c h) (ρ : ℤ → transform_compatible n K)
    (hρ : ∀ i j, ∀ y ∈ wt L h j, (j = i → ρ i *ᵥ y = y) ∧ (j ≠ i → ρ i *ᵥ y = 0)) (i : ℤ) (z : complex_coordinate_condition n K) :
    ρ i *ᵥ z ∈ wt L h i := by
  have : ad L K h * ρ i = (i : K) • ρ i := matrix_ext_of_weight_spaces_1 hz fun j _ y hy => by
    rw [← mulVec_mulVec, smul_mulVec]
    by_cases hji : j = i
    · subst hji; rw [((hρ j j y hy).1 rfl)]; exact mem_weight_iff_ad_mul_vec.1 hy
    · rw [(hρ i j y hy).2 hji, mulVec_zero, smul_zero]
  rw [mem_weight_iff_ad_mul_vec, mulVec_mulVec, this, smul_mulVec]

theorem eq_sum_weight_projections_1 {c : ℕ} {h : complex_coordinate_condition n K} (hz : IntegralMatrixRealization L c h) (ρ : ℤ → transform_compatible n K)
    (hρ : ∀ i j, ∀ y ∈ wt L h j, (j = i → ρ i *ᵥ y = y) ∧ (j ≠ i → ρ i *ᵥ y = 0)) (z : complex_coordinate_condition n K) :
    z = ∑ i ∈ Finset.Icc (-c : ℤ) c, ρ i *ᵥ z := by
  have h1 : (1 : transform_compatible n K) = ∑ i ∈ Finset.Icc (-c : ℤ) c, ρ i := matrix_ext_of_weight_spaces_1 hz fun j hj y hy => by
    rw [one_mulVec, Matrix.sum_mulVec, Finset.sum_eq_single j]
    · exact ((hρ j j y hy).1 rfl).symm
    · intro i _ hij; exact (hρ i j y hy).2 (Ne.symm hij)
    · intro hj'; exact absurd (Finset.mem_Icc.2 hj) hj'
  conv_lhs => rw [← one_mulVec z, h1]
  rw [Matrix.sum_mulVec]
end h_arg_13023

section h_arg_979
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}
  (d : LocalMatrixAlgebraData L l c a β B δ w t)

theorem ad_commute_of_decomposition : ad L ℚ_[l] d.x * ad L ℚ_[l] d.h = ad L ℚ_[l] d.h * ad L ℚ_[l] d.x := by
  have h0 : ad L ℚ_[l] d.h *ᵥ d.x = 0 := by simpa [mem_weight_iff_ad_mul_vec] using d.ty.1.conjugate_matrix_action_bound.2.2.1
  exact (ad_commute_of_bracket_zero h0).symm

theorem adjoint_generator_mem_range {y : complex_coordinate_condition n ℚ_[l]} (hy : y ∈ LinearMap.range d.e.mulVecLin) :
    ad L ℚ_[l] d.x *ᵥ y ∈ LinearMap.range d.e.mulVecLin := by
  rw [mem_range_iff_fixed] at hy ⊢
  have : ad L ℚ_[l] d.x *ᵥ y = d.e *ᵥ (ad L ℚ_[l] (d.e *ᵥ d.x) *ᵥ y) := by
    conv_lhs => rw [← hy]
    rw [mulVec_mulVec, ad_mul_projection_eq d, ← mulVec_mulVec]
  rw [this, mulVec_mulVec, d.ty.1.clear_denominators_of_polynomial_relation.1]

theorem adjoint_neutral_mem_range {y : complex_coordinate_condition n ℚ_[l]} (hy : y ∈ LinearMap.range d.e.mulVecLin) :
    ad L ℚ_[l] d.h *ᵥ y ∈ LinearMap.range d.e.mulVecLin :=
  range_is_lie_subalgebra d d.h ((mem_range_iff_fixed d).2 d.ty.1.mem.1) y hy

theorem eq_zero_of_large_weight {prime_weight_condition_4 : ℕ} (hg : prime_weight_level_condition L l β prime_weight_condition_4 c) {y : complex_coordinate_condition n ℚ_[l]} {k : ℤ}
    (hyV : y ∈ LinearMap.range d.e.mulVecLin) (uniform_points_of_field_descent : y ∈ lo L (-d.h) (-1)) (hyx : y ∈ wt L d.x k)
    (hk : ¬ |k| ≤ 1) : y = 0 := by
  have hb : Ari_100 (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ β) d.h := d.norm_sq_mul_pow_le_sum_of_squares.1 d.h (by simp)
  choose ρ hρ using fun i : ℤ => hg d.h d.ty.1.conjugate_matrix_action_bound.1 hb {i}
  have h_loc_17569 : ∀ i j, ∀ y ∈ wt L d.h j, (j = i → ρ i *ᵥ y = y) ∧ (j ≠ i → ρ i *ᵥ y = 0) := fun i j y hy =>
    ⟨fun e => ((hρ i).2.2 j y hy).1 (by simp [e]), fun e => ((hρ i).2.2 j y hy).2 (by simpa using e)⟩
  rw [eq_sum_weight_projections_1 d.ty.1.conjugate_matrix_action_bound.1 ρ h_loc_17569 y]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : ρ i *ᵥ y ∈ LinearMap.range d.e.mulVecLin := invariant_submodule_of_matrix (hρ i).1 _ (fun z hz => adjoint_neutral_mem_range d hz) y hyV
  have h2 : ρ i *ᵥ y ∈ wt L d.x k :=
    invariant_submodule_of_matrix (hρ i).1 (wt L d.x k) (fun z hz => mul_vec_mem_weight_space_1 (ad_commute_of_decomposition d).symm hz) y hyx
  have h3 := projection_mem_weight d.ty.1.conjugate_matrix_action_bound.1 ρ h_loc_17569 i y
  by_cases hi : i = 0
  · subst hi
    have hle : lo L (-d.h) (-1) ≤ LinearMap.ker (ρ 0).mulVecLin := iSup₂_le fun j hj z hz => by
      have := (h_loc_17569 0 (-j) z (mem_weight_neg_iff.1 hz)).2 (by omega)
      simpa using this
    simpa using hle uniform_points_of_field_descent
  · by_contra eva_108
    exact hk (d.ty.1.differential_bound_of_chart_power _ i k ((mem_range_iff_fixed d).1 h1) h3 h2 eva_108 hi).1

theorem padic_radius_bound {prime_weight_condition_4 : ℕ} (hg : prime_weight_level_condition L l β prime_weight_condition_4 c) {y : complex_coordinate_condition n ℚ_[l]} {r : ℝ} (hr : 0 ≤ r)
    (hyV : y ∈ LinearMap.range d.e.mulVecLin) (uniform_points_of_field_descent : y ∈ lo L (-d.h) (-1)) (hy : Ari_100 (exists_homogeneous_polynomial_over_algebra l) r y) :
    Ari_100 (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ a * (((l : ℝ) ^ β) ^ prime_weight_condition_4 * r)) (d.t₀⁻¹.1 *ᵥ y) := by
  obtain ⟨π, hπ⟩ := exists_bounded_weight_projectors d hg
  have hπ' : ∀ i j, ∀ y ∈ wt L d.x j, (j = i → π i *ᵥ y = y) ∧ (j ≠ i → π i *ᵥ y = 0) :=
    fun i j y hy => (hπ i).2.2 j y hy
  have hs := matrix_eq_sum_weight_projectors d π hπ' (fun i => (l : ℚ_[l]) ^ (-((a : ℤ) * i))) (fun j y hy => inverse_action_on_weight_space d hy)
  have hxh : ad L ℚ_[l] d.x * ad L ℚ_[l] (-d.h) = ad L ℚ_[l] (-d.h) * ad L ℚ_[l] d.x := by
    rw [finite_scale_index.L.ad_neg_2, mul_neg, neg_mul, ad_commute_of_decomposition d]
  have hB : (0 : ℝ) ≤ (l : ℝ) ^ a * (((l : ℝ) ^ β) ^ prime_weight_condition_4 * r) := mul_nonneg (by positivity) (mul_nonneg (by positivity) hr)
  rw [hs, Matrix.sum_mulVec]
  intro p
  rw [Finset.sum_apply]
  refine log_sum_le_weighted_fibre_sum _ hB fun i _ => ?_
  rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, map_mul]
  by_cases hk : |i| ≤ 1
  · have h1 : ‖(l : ℚ_[l]) ^ (-((a : ℤ) * i))‖ ≤ (l : ℝ) ^ a := by
      rw [Padic.norm_p_zpow, neg_neg, ← zpow_natCast]
      apply zpow_le_zpow_right₀ one_le_prime_parameter_1
      have := abs_le.1 hk
      have ha : (0 : ℤ) ≤ a := by positivity
      nlinarith
    exact mul_le_mul h1 ((hπ i).2.1.exi_110 hy (by positivity) hr p) ((exists_homogeneous_polynomial_over_algebra l).ν.nonneg _) (by positivity)
  · have h0 : π i *ᵥ y = 0 := eq_zero_of_large_weight d hg
      (invariant_submodule_of_matrix (hπ i).1 _ (fun z hz => adjoint_generator_mem_range d hz) y hyV)
      (invariant_submodule_of_matrix (hπ i).1 (lo L (-d.h) (-1)) (fun z hz => mul_vec_mem_low hxh (-1) hz) y uniform_points_of_field_descent)
      (projection_mem_weight d.ty.1.conjugate_matrix_action_bound.2.1 π hπ' i y) hk
    rw [h0, Pi.zero_apply, AbsoluteValue.map_zero, mul_zero]; exact hB

end h_arg_979

section h_arg_2367
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}
  (d : LocalMatrixAlgebraData L l c a β B δ w t)

theorem commute_of_determinant_equations {z : complex_coordinate_condition n ℚ_[l]} {M : transform_compatible n ℚ_[l]} (hz : Commute (ad L ℚ_[l] z) M) {G' : rational_transform_condition_1 n l} (hG' : determinant_product_equations L z G') :
    Commute G'.1 M := by
  rw [hG'.2]; unfold IsNilpotent.exp
  exact Commute.sum_left _ _ _ fun i _ => (hz.pow_left i).smul_left _

theorem inverse_commutes_with_ad : t⁻¹.1 * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * t⁻¹.1 := by
  obtain ⟨h_le_4013, h_loc_3150⟩ := mem_group_and_fix_vector d
  obtain ⟨⟨-, h_arg_14702⟩, -, -⟩ := commutes_with_element_and_inverse h_le_4013
  have h_loc_6734 : t⁻¹.1 *ᵥ d.h' = d.h' := by
    conv_lhs => rw [← h_loc_3150]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  rw [h_arg_14702, h_loc_6734]

theorem determinant_equations_parabolic_action {prime_weight_condition_4 extend_local_section polynomial_index_type_3 C : ℕ} (hC : extend_local_section + prime_weight_condition_4 + polynomial_index_type_3 + 2 ≤ C) (hg : prime_weight_level_condition L l β prime_weight_condition_4 c)
    (hgu : arithmetic_matrix_subgroup L ℚ_[l] ≤ G L ℚ_[l])
    (hconj : ∀ y g (k : rational_transform_condition_1 n l), determinant_product_equations L y g → SurjectiveParabolicLieEndomorphism L k.1 → determinant_product_equations L (k.1 *ᵥ y) (k * g * k⁻¹))
    (parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ y, IsNilpotent (ad L ℚ_[l] y) → ∃ g, determinant_product_equations L y g ∧ determinant_product_equations L (-y) g⁻¹ ∧ ∀ r, 0 ≤ r → r ≤ (l : ℝ) ^ β →
      Ari_100 (exists_homogeneous_polynomial_over_algebra l) r y → SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (((l : ℝ) ^ β) ^ extend_local_section * r) (g.1 - 1))
    {q : rational_transform_condition_1 n l} {y : complex_coordinate_condition n ℚ_[l]} (hyV : y ∈ LinearMap.range d.e.mulVecLin) (uniform_points_of_field_descent : y ∈ lo L (-d.h) (-1))
    (hy : Ari_100 (exists_homogeneous_polynomial_over_algebra l) (((l : ℝ) ^ β) ^ polynomial_index_type_3 * ((l : ℝ) ^ (a + C * β))⁻¹) y) (hq : determinant_product_equations L y q) :
    t⁻¹ * q * t ∈ d.K' := by
  have hlo_200 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have h_le_8110 : (l : ℝ) ≠ 0 := hlo_200.ne'
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  obtain ⟨h_le_4013, h_loc_3150⟩ := mem_group_and_fix_vector d
  obtain ⟨⟨h_loc_19150, h_arg_14702⟩, -, -⟩ := commutes_with_element_and_inverse h_le_4013
  have hQ : determinant_product_equations L (t⁻¹.1 *ᵥ y) (t⁻¹ * q * t) := by simpa using hconj y q t⁻¹ hq h_arg_14702
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have hr0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ polynomial_index_type_3 * ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have h_loc_8439 : Ari_100 (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ β * ((l : ℝ) ^ a * (((l : ℝ) ^ β) ^ prime_weight_condition_4 * (((l : ℝ) ^ β) ^ polynomial_index_type_3 *
      ((l : ℝ) ^ (a + C * β))⁻¹)))) (t⁻¹.1 *ᵥ y) := by
    rw [hti, ← mulVec_mulVec]
    exact d.norm_sq_mul_pow_le_sum_of_squares.2.2.2.2.exi_110 (padic_radius_bound d hg hr0 hyV uniform_points_of_field_descent hy) analytic_polynomial_condition_of_special_linear (by positivity)
  have e1 : (l : ℝ) ^ β * ((l : ℝ) ^ a * (((l : ℝ) ^ β) ^ prime_weight_condition_4 * (((l : ℝ) ^ β) ^ polynomial_index_type_3 *
      ((l : ℝ) ^ (a + C * β))⁻¹))) = ((l : ℝ) ^ β) ^ (prime_weight_condition_4 + polynomial_index_type_3 + 1) / (l : ℝ) ^ (C * β) := by
    rw [pow_add (l : ℝ) a]; field_simp; ring
  have hz : Ari_100 (exists_homogeneous_polynomial_over_algebra l) (((l : ℝ) ^ β) ^ (prime_weight_condition_4 + polynomial_index_type_3 + 1) / (l : ℝ) ^ (C * β)) (t⁻¹.1 *ᵥ y) := e1 ▸ h_loc_8439
  have h_loc_21028 : ((l : ℝ) ^ β) ^ (prime_weight_condition_4 + polynomial_index_type_3 + 1) / (l : ℝ) ^ (C * β) ≤ (l : ℝ) ^ β := by
    rw [div_le_iff₀ (pow_pos hlo_200 _)]
    calc ((l : ℝ) ^ β) ^ (prime_weight_condition_4 + polynomial_index_type_3 + 1) = (l : ℝ) ^ β * (l : ℝ) ^ ((prime_weight_condition_4 + polynomial_index_type_3) * β) := by ring
      _ ≤ (l : ℝ) ^ β * (l : ℝ) ^ (C * β) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_prime_parameter_1 (by nlinarith)) analytic_polynomial_condition_of_special_linear
  have h_lt_505 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ (prime_weight_condition_4 + polynomial_index_type_3 + 1) / (l : ℝ) ^ (C * β) := by positivity
  obtain ⟨g', h_loc_8753, h_loc_16025, h_le_6157⟩ := parabolic_lie_automorphism_exp_of_nilpotent_ad _ hQ.1
  have h_loc_21465 : t⁻¹ * q * t = g' := determinant_equations_unique hQ h_loc_8753
  obtain ⟨g'', h_arg_280, -, h_arg_3912⟩ := parabolic_lie_automorphism_exp_of_nilpotent_ad (-(t⁻¹.1 *ᵥ y)) (by rw [finite_scale_index.L.ad_neg_2]; exact hQ.1.neg)
  have hQi : (t⁻¹ * q * t)⁻¹ = g'' := by rw [h_loc_21465]; exact determinant_equations_unique h_loc_16025 h_arg_280
  have hε : ((l : ℝ) ^ β) ^ extend_local_section * (((l : ℝ) ^ β) ^ (prime_weight_condition_4 + polynomial_index_type_3 + 1) / (l : ℝ) ^ (C * β)) ≤ ‖(3 : ℚ_[l])‖ := by
    rw [← mul_div_assoc, ← pow_add]; exact prime_power_ratio_le_padic_norm d _ C (by omega)
  have hn3 := padic_norm_three_bounds (l := l)
  have h3a : |‖(3 : ℚ_[l])‖| = ‖(3 : ℚ_[l])‖ := abs_of_nonneg (norm_nonneg _)
  have h_loc_3705 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) |‖(3 : ℚ_[l])‖| ((t⁻¹ * q * t).1 - 1) := by
    rw [h3a, h_loc_21465]; exact separating_coordinates_mono_1 (h_le_6157 _ h_lt_505 h_loc_21028 hz) hε
  have h_le_3344 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) |‖(3 : ℚ_[l])‖| ((t⁻¹ * q * t)⁻¹.1 - 1) := by
    rw [h3a, hQi]; exact separating_coordinates_mono_1 (h_arg_3912 _ h_lt_505 h_loc_21028 (fun i => by simpa using hz i)) hε
  have h_le_5294 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 (t⁻¹ * q * t).1 := unit_bound_of_sub_one_bound h_loc_3705 (by rw [h3a]; exact hn3.2)
  have h_loc_24762 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 (t⁻¹ * q * t)⁻¹.1 := unit_bound_of_sub_one_bound h_le_3344 (by rw [h3a]; exact hn3.2)
  have h_mem_205 : q ∈ G L ℚ_[l] := hgu (Subgroup.subset_closure ⟨y, hq⟩)
  have h_loc_4582 : t⁻¹ * q * t ∈ G L ℚ_[l] := mul_mem (mul_mem (inv_mem h_le_4013) h_mem_205) h_le_4013
  have h_loc_21546 : t⁻¹ * q * t ∈ prime_level_subgroup_1 L l := show _ ∈ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) ‖(3 : ℚ_[l])‖ from
    mem_bounded_family_of_inverse_bounds h_loc_4582 h_le_5294 h_loc_24762 h_loc_3705 h_le_3344
  have h_loc_6386 : ad L ℚ_[l] d.h' *ᵥ (t⁻¹.1 *ᵥ y) = 0 := by
    have hy1 : d.e₁ *ᵥ y = y := fixed_by_larger_projection d ((mem_range_iff_fixed d).1 hyV)
    rw [mulVec_mulVec, ← inverse_commutes_with_ad d, ← mulVec_mulVec, ← hy1, mulVec_mulVec (M := ad L ℚ_[l] d.h'), ad_mul_projection_eq_zero_1 d,
      zero_mulVec, mulVec_zero]
  have c1 : Commute (t⁻¹ * q * t).1 (ad L ℚ_[l] d.h') :=
    commute_of_determinant_equations (show Commute (ad L ℚ_[l] d.h') _ from ad_commute_of_bracket_zero h_loc_6386).symm hQ
  have h_loc_14689 : determinant_product_equations L (-(t⁻¹.1 *ᵥ y)) (t⁻¹ * q * t)⁻¹ := by rw [h_loc_21465]; exact h_loc_16025
  have h_loc_5164 : ad L ℚ_[l] d.h' *ᵥ (-(t⁻¹.1 *ᵥ y)) = 0 := by rw [mulVec_neg, h_loc_6386, neg_zero]
  have c2 : Commute (t⁻¹ * q * t)⁻¹.1 (ad L ℚ_[l] d.h') :=
    commute_of_determinant_equations (show Commute (ad L ℚ_[l] d.h') _ from ad_commute_of_bracket_zero h_loc_5164).symm h_loc_14689
  have h_loc_8746 : t⁻¹ * q * t ∈ preserves_product_and_polynomial L (exists_homogeneous_polynomial_over_algebra l) d.h' ((l : ℝ) ^ a)⁻¹ := arithmetic_family_approximation h_le_5294 h_loc_24762
    (fun i x hx s hs hxs => ⟨_, mul_vec_mem_low c1.eq i hx, by simpa using h_le_5294.exi_110 hxs zero_le_one hs,
      by rw [sub_self]; exact arithmetic_family_zero (mul_nonneg (abs_nonneg _) hs)⟩)
    (fun i x hx s hs hxs => ⟨_, mul_vec_mem_low c2.eq i hx, by simpa using h_loc_24762.exi_110 hxs zero_le_one hs,
      by rw [sub_self]; exact arithmetic_family_zero (mul_nonneg (abs_nonneg _) hs)⟩)
  exact Subgroup.mem_inf.2 ⟨h_loc_21546, h_loc_8746⟩

end h_arg_2367

section h_arg_10581
variable {R : Type} [Ring R]
theorem idempotent_gluing_mul_inverse {k k' e : R} (h1 : k * k' = 1) (h3 : e * k = k * e) (h5 : e * e = e) :
    (e + (1 - e) * k) * (e + (1 - e) * k') = 1 := by
  linear_combination (norm := noncomm_ring) h5 - h5 * k' - k * h5 - h3 * e + (1 - e) * h1 + h5 * k * k' +
    (1 - e) * h3 * k'
theorem partial_inverse_mul_decomposition {g g' e k : R} (h1 : g' * g = 1) (h3 : e * g = g * e) (hE : (1 - e) * g = (1 - e) * k) :
    (g' * e + (1 - e)) * g = e + (1 - e) * k := by
  linear_combination (norm := noncomm_ring) h1 * e + g' * h3 + hE
theorem complementary_blocks_commute {u k e : R} (hu1 : e * u = u * e) (h_le_274 : (1 - e) * k = k * (1 - e)) (h_loc_22855 : (1 - e) * u = 1 - e)
    (h_mem_758 : u * (1 - e) = 1 - e) : (e + (1 - e) * k) * u = u * (e + (1 - e) * k) := by
  linear_combination (norm := noncomm_ring) hu1 + h_le_274 * u + k * h_loc_22855 - h_mem_758 * k - h_le_274
theorem idempotent_extension_mul_complement {g e : R} (h5 : e * e = e) : (g * e + (1 - e)) * (1 - e) = 1 - e := by
  linear_combination (norm := noncomm_ring) h5 - g * h5
end h_arg_10581

section h_arg_11811
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}
  (d : LocalMatrixAlgebraData L l c a β B δ w t)

theorem ratio_and_inverse_commute_with_adjoint : Commute (d.t₀⁻¹ * t).1 (ad L ℚ_[l] d.h') ∧ Commute (d.t₀⁻¹ * t)⁻¹.1 (ad L ℚ_[l] d.h') := by
  obtain ⟨h_le_4013, h_loc_3150⟩ := mem_group_and_fix_vector d
  obtain ⟨⟨h_loc_19150, -⟩, -, -⟩ := commutes_with_element_and_inverse h_le_4013
  have h_loc_14391 : Commute t.1 (ad L ℚ_[l] d.h') := by show _ = _; rw [h_loc_19150, h_loc_3150]
  have h_loc_7830 : Commute t⁻¹.1 (ad L ℚ_[l] d.h') := inverse_commutes_with_ad d
  have h_loc_15477 := commute_torus_of_commute_ad d (M := ad L ℚ_[l] d.h') (ad_commutes_auxiliary d).symm
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul]; exact h_loc_15477.2.mul_left h_loc_14391
  · rw [_root_.mul_inv_rev, inv_inv, Units.val_mul]; exact h_loc_7830.mul_left h_loc_15477.1

theorem conjugate_list_product (s : List (rational_transform_condition_1 n l)) (x : rational_transform_condition_1 n l) : x⁻¹ * s.prod * x = (s.map fun q => x⁻¹ * q * x).prod := by
  induction s with
  | nil => simp
  | cons q s ih => rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]; group

theorem period_isogeny_radius_mono {c' : ℕ} {V : Submodule ℚ_[l] (complex_coordinate_condition n ℚ_[l])} {h : complex_coordinate_condition n ℚ_[l]} {r r' : ℝ} {u : rational_transform_condition_1 n l}
    (hu : PeriodIsogenyData L (exists_homogeneous_polynomial_over_algebra l) c' V h r u) (hr : r ≤ r') : PeriodIsogenyData L (exists_homogeneous_polynomial_over_algebra l) c' V h r' u := by
  obtain ⟨s, h1, h2, h3⟩ := hu
  exact ⟨s, h1, h2, fun g hg => by obtain ⟨y, hy, hyr, hex⟩ := h3 g hg; exact ⟨y, hy, arithmetic_function_family_mono_1 hyr hr, hex⟩⟩

end h_arg_11811

section h_arg_4953
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}
  (d : LocalMatrixAlgebraData L l c a β B δ w t)

theorem conjugate_correction_bound {C : ℕ} (hC : 4 ≤ C) {κ Y : rational_transform_condition_1 n l} (h_lt_653 : κ ∈ preserves_product_and_polynomial L (exists_homogeneous_polynomial_over_algebra l) d.h' ((l : ℝ) ^ (a + C * β))⁻¹)
    (h_le_1469 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) |((l : ℝ) ^ (C * β))⁻¹| (κ.1 - 1))
    (hY : Y.1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ.1) * (d.t₀⁻¹ * t).1) :
    SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 Y.1 ∧ SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) |‖(3 : ℚ_[l])‖| (Y.1 - 1) ∧
    ∀ i, ∀ x ∈ lo L d.h' i, ∀ s, 0 ≤ s → Ari_100 (exists_homogeneous_polynomial_over_algebra l) s x → ∃ y ∈ lo L d.h' i, Ari_100 (exists_homogeneous_polynomial_over_algebra l) s y ∧
      Ari_100 (exists_homogeneous_polynomial_over_algebra l) (|((l : ℝ) ^ a)⁻¹| * s) (Y.1 *ᵥ x - y) := by
  have hlo_200 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hb1 := one_le_prime_pow (l := l) β
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have hm := d.norm_sq_mul_pow_le_sum_of_squares.2.2.2.1
  have hmi := d.norm_sq_mul_pow_le_sum_of_squares.2.2.2.2
  have h_loc_3752 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ β) (1 - d.e₁) := separating_coordinates_sub (separating_coordinates_mono_1 separating_identity hb1) d.norm_sq_mul_pow_le_sum_of_squares.2.2.1
  have h_loc_1135 : |((l : ℝ) ^ (C * β))⁻¹| = ((l : ℝ) ^ (C * β))⁻¹ := abs_of_pos (inv_pos.2 (pow_pos hlo_200 _))
  have h_le_6454 : Y.1 - 1 = (d.t₀⁻¹ * t)⁻¹.1 * ((1 - d.e₁) * (κ.1 - 1)) * (d.t₀⁻¹ * t).1 := by
    rw [hY, show d.e₁ + (1 - d.e₁) * κ.1 = 1 + (1 - d.e₁) * (κ.1 - 1) by noncomm_ring, mul_add, add_mul, mul_one,
      Units.inv_mul, add_sub_cancel_left]
  have h_mem_2364 : ((l : ℝ) ^ β) ^ 3 * ((l : ℝ) ^ (C * β))⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (pow_pos hlo_200 _), one_mul, ← pow_mul]
    exact pow_le_pow_right₀ one_le_prime_parameter_1 (by nlinarith)
  have h_cont_24 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ β * ((l : ℝ) ^ β * |((l : ℝ) ^ (C * β))⁻¹|) * (l : ℝ) ^ β) (Y.1 - 1) := by
    rw [h_le_6454]; exact (hmi.mul (h_loc_3752.mul h_le_1469 analytic_polynomial_condition_of_special_linear (abs_nonneg _)) analytic_polynomial_condition_of_special_linear (by positivity)).mul hm (by positivity) analytic_polynomial_condition_of_special_linear
  have h3 := prime_power_ratio_le_padic_norm d 3 C (by omega)
  have h_loc_17431 : (l : ℝ) ^ β * ((l : ℝ) ^ β * |((l : ℝ) ^ (C * β))⁻¹|) * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖ := by
    rw [h_loc_1135]; refine le_trans (le_of_eq ?_) h3; rw [div_eq_mul_inv]; ring
  have h3a : |‖(3 : ℚ_[l])‖| = ‖(3 : ℚ_[l])‖ := abs_of_nonneg (norm_nonneg _)
  have h_loc_9927 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) |‖(3 : ℚ_[l])‖| (Y.1 - 1) := by rw [h3a]; exact separating_coordinates_mono_1 h_cont_24 h_loc_17431
  have h_le_3682 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 Y.1 := unit_bound_of_sub_one_bound h_loc_9927 (by rw [h3a]; exact (padic_norm_three_bounds (l := l)).2)
  refine ⟨h_le_3682, h_loc_9927, fun i x hx s hs hxs => ?_⟩
  obtain ⟨h_loc_16495, h_loc_17233⟩ := ratio_and_inverse_commute_with_adjoint d
  have h_le_8669 := mul_vec_mem_low h_loc_16495.eq i hx
  obtain ⟨y₁, hy₁, -, h_arg_1424⟩ := exists_arithmetic_approximation h_lt_653 i _ h_le_8669 ((l : ℝ) ^ β * s) (mul_nonneg analytic_polynomial_condition_of_special_linear hs) (hm.exi_110 hxs analytic_polynomial_condition_of_special_linear hs)
  have ce : d.e₁ * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * d.e₁ := d.cut.1 d.h'
  have block_matrix_complexity_bound : (1 - d.e₁) * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * (1 - d.e₁) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, ce]
  have hy₀ : (d.t₀⁻¹ * t)⁻¹.1 *ᵥ (d.e₁ *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ x) + (1 - d.e₁) *ᵥ y₁) ∈ lo L d.h' i :=
    mul_vec_mem_low h_loc_17233.eq i (Submodule.add_mem _ (mul_vec_mem_low ce i h_le_8669) (mul_vec_mem_low block_matrix_complexity_bound i hy₁))
  have hlo_101 : Y.1 *ᵥ x - (d.t₀⁻¹ * t)⁻¹.1 *ᵥ (d.e₁ *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ x) + (1 - d.e₁) *ᵥ y₁) =
      (d.t₀⁻¹ * t)⁻¹.1 *ᵥ ((1 - d.e₁) *ᵥ (κ.1 *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ x) - y₁)) := by
    rw [hY]; simp only [← mulVec_mulVec, add_mulVec, mulVec_sub, mulVec_add]; abel
  have h_loc_23715 := hmi.exi_110 (h_loc_3752.exi_110 h_arg_1424 analytic_polynomial_condition_of_special_linear (mul_nonneg (abs_nonneg _) (mul_nonneg analytic_polynomial_condition_of_special_linear hs))) analytic_polynomial_condition_of_special_linear
    (mul_nonneg analytic_polynomial_condition_of_special_linear (mul_nonneg (abs_nonneg _) (mul_nonneg analytic_polynomial_condition_of_special_linear hs)))
  have hra : |((l : ℝ) ^ a)⁻¹| = ((l : ℝ) ^ a)⁻¹ := abs_of_pos (inv_pos.2 (pow_pos hlo_200 _))
  have h_le_308 : |((l : ℝ) ^ (a + C * β))⁻¹| = ((l : ℝ) ^ a)⁻¹ * ((l : ℝ) ^ (C * β))⁻¹ := by
    rw [abs_of_pos (inv_pos.2 (pow_pos hlo_200 _)), pow_add, mul_inv]
  have hfin : (l : ℝ) ^ β * ((l : ℝ) ^ β * (|((l : ℝ) ^ (a + C * β))⁻¹| * ((l : ℝ) ^ β * s))) ≤
      |((l : ℝ) ^ a)⁻¹| * s := by
    rw [h_le_308, hra]
    calc _ = (((l : ℝ) ^ β) ^ 3 * ((l : ℝ) ^ (C * β))⁻¹) * (((l : ℝ) ^ a)⁻¹ * s) := by ring
      _ ≤ 1 * (((l : ℝ) ^ a)⁻¹ * s) := mul_le_mul_of_nonneg_right h_mem_2364 (mul_nonneg (inv_nonneg.2 (by positivity)) hs)
      _ = _ := one_mul _
  rw [← hlo_101] at h_loc_23715
  exact exists_approximate_linear_solution h_le_3682 hs hxs hy₀ (arithmetic_function_family_mono_1 h_loc_23715 hfin)
    (by rw [hra]; exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_prime_parameter_1)) (abs_nonneg _)

end h_arg_4953

section h_arg_11334
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}
  (d : LocalMatrixAlgebraData L l c a β B δ w t)

theorem small_congruence_estimate {g : rational_transform_condition_1 n l} (h_le_7478 : g ∈ G L ℚ_[l]) (hgh : g.1 *ᵥ d.h = d.h) (h_loc_18451 : w * g = g * w) {ε : ℝ}
    (hε0 : 0 ≤ ε) (h1 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) ε (g.1 - 1)) (h2 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) ε (g⁻¹.1 - 1))
    (hε : ε * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖) :
    ∃ m₁ : rational_transform_condition_1 n l, m₁ ∈ prime_level_subgroup_1 L l ⊓ smooth_mollifier_commutator_deriv_bound {δ.1, w.1} ∧ m₁⁻¹.1 = g⁻¹.1 * d.e₁ + (1 - d.e₁) := by
  obtain ⟨⟨h_loc_19813, h_arg_8336⟩, mem_bot_of_is_algebraic, h_cont_65⟩ := commutes_with_element_and_inverse h_le_7478
  have he : d.e₁ * d.e₁ = d.e₁ := d.cut.2.1
  have c1 : d.e₁ * g.1 = g.1 * d.e₁ := mem_bot_of_is_algebraic _ d.cut.1
  have c2 : d.e₁ * g⁻¹.1 = g⁻¹.1 * d.e₁ := h_cont_65 _ d.cut.1
  let m₁ : rational_transform_condition_1 n l := ⟨g.1 * d.e₁ + (1 - d.e₁), g⁻¹.1 * d.e₁ + (1 - d.e₁), corner_extension_mul_inverse (Units.mul_inv g) c2 he,
    corner_extension_mul_inverse (Units.inv_mul g) c1 he⟩
  have h_mem_1505 : (1 - d.e₁) ∈ exists_common_valuation_denominator L ℚ_[l] := by
    intro x; rw [sub_mul, mul_sub, one_mul, mul_one, d.cut.1 x]
  have h_loc_10250 : SurjectiveParabolicLieEndomorphism L m₁.1 := fun x => by
    have hx : ad L ℚ_[l] (m₁.1 *ᵥ x) = g.1 * d.e₁ * ad L ℚ_[l] x * g⁻¹.1 + (1 - d.e₁) * ad L ℚ_[l] x := by
      show ad L ℚ_[l] ((g.1 * d.e₁ + (1 - d.e₁)) *ᵥ x) = _
      rw [add_mulVec, finite_scale_index.L.ad_add_3, ← mulVec_mulVec, h_loc_19813.adjoint_matrix_eq (Units.mul_inv g), ad_mul_vec_eq_mul_ad d.cut.1, ad_mul_vec_eq_mul_ad h_mem_1505]
      simp only [mul_assoc]
    rw [hx]
    exact idempotent_extension_intertwines (Units.inv_mul g) (d.cut.1 x) c1 c2 he
  have h_loc_22494 : SurjectiveParabolicLieEndomorphism L m₁⁻¹.1 := h_loc_10250.exi_104 (Units.mul_inv m₁)
  have hcz : ∀ z ∈ exists_common_valuation_denominator L ℚ_[l], z * m₁.1 = m₁.1 * z := fun z hz =>
    commute_idempotent_extension (mem_bot_of_is_algebraic z hz) (common_denominators_commute (det_killing_form_ne_zero d) hz d.cut.1)
  have h_mem_2029 : ∀ z ∈ exists_common_valuation_denominator L ℚ_[l], z * m₁⁻¹.1 = m₁⁻¹.1 * z := fun z hz =>
    commute_idempotent_extension (h_cont_65 z hz) (common_denominators_commute (det_killing_form_ne_zero d) hz d.cut.1)
  have h_le_6811 : m₁ ∈ G L ℚ_[l] := Subgroup.mem_inf.2 ⟨(Submonoid.mem_units_iff _ _).2 ⟨h_loc_10250, h_loc_22494⟩,
    (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.mem_centralizer_iff.2 hcz, Submonoid.mem_centralizer_iff.2 h_mem_2029⟩⟩
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have h_loc_3752 := d.norm_sq_mul_pow_le_sum_of_squares.2.2.1
  have hm1 : m₁.1 - 1 = (g.1 - 1) * d.e₁ := by show g.1 * d.e₁ + (1 - d.e₁) - 1 = _; noncomm_ring
  have par_101 : m₁⁻¹.1 - 1 = (g⁻¹.1 - 1) * d.e₁ := by show g⁻¹.1 * d.e₁ + (1 - d.e₁) - 1 = _; noncomm_ring
  have h3a : |‖(3 : ℚ_[l])‖| = ‖(3 : ℚ_[l])‖ := abs_of_nonneg (norm_nonneg _)
  have evr_100 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) |‖(3 : ℚ_[l])‖| (m₁.1 - 1) := by rw [hm1, h3a]; exact separating_coordinates_mono_1 (h1.mul h_loc_3752 hε0 analytic_polynomial_condition_of_special_linear) hε
  have blm_100 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) |‖(3 : ℚ_[l])‖| (m₁⁻¹.1 - 1) := by rw [par_101, h3a]; exact separating_coordinates_mono_1 (h2.mul h_loc_3752 hε0 analytic_polynomial_condition_of_special_linear) hε
  have polynomial_bound_by_sixth_power := (padic_norm_three_bounds (l := l)).2
  have h_loc_1336 : m₁ ∈ prime_level_subgroup_1 L l := show _ ∈ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) ‖(3 : ℚ_[l])‖ from
    mem_bounded_family_of_inverse_bounds h_le_6811 (unit_bound_of_sub_one_bound evr_100 (by rw [h3a]; exact polynomial_bound_by_sixth_power)) (unit_bound_of_sub_one_bound blm_100 (by rw [h3a]; exact polynomial_bound_by_sixth_power)) evr_100 blm_100
  have h_loc_17229 : m₁.1 * (1 - d.e₁) = 1 - d.e₁ := idempotent_extension_mul_complement he
  have h_loc_5715 : d.e₁ *ᵥ d.h = d.h := fixed_by_larger_projection d d.ty.1.mem.1
  have h_loc_1466 : g⁻¹.1 *ᵥ d.h = d.h := by
    conv_lhs => rw [← hgh]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hfx : m₁ ∈ projection_sum_smul_eq_self d.h := (Submonoid.mem_units_iff _ _).2
    ⟨by show (g.1 * d.e₁ + (1 - d.e₁)) *ᵥ d.h = d.h
        rw [add_mulVec, ← mulVec_mulVec, h_loc_5715, hgh, sub_mulVec, one_mulVec, h_loc_5715, sub_self, add_zero],
     by show (g⁻¹.1 * d.e₁ + (1 - d.e₁)) *ᵥ d.h = d.h
        rw [add_mulVec, ← mulVec_mulVec, h_loc_5715, h_loc_1466, sub_mulVec, one_mulVec, h_loc_5715, sub_self, add_zero]⟩
  have hδ : m₁ ∈ smooth_mollifier_commutator_deriv_bound {δ.1} := (d.ww.2.2 m₁ h_le_6811).1 h_loc_17229 hfx
  have hwG := (commutes_with_element_and_inverse d.ww.1).2
  have hwe : w.1 * d.e₁ = d.e₁ * w.1 := (hwG.1 _ d.cut.1).symm
  have h_loc_7995 : w.1 * g.1 = g.1 * w.1 := by rw [← Units.val_mul, h_loc_18451, Units.val_mul]
  have h_loc_14033 : w.1 * g⁻¹.1 = g⁻¹.1 * w.1 := by
    have : w * g⁻¹ = g⁻¹ * w := by rw [mul_inv_eq_iff_eq_mul, mul_assoc, h_loc_18451, inv_mul_cancel_left]
    rw [← Units.val_mul, this, Units.val_mul]
  have hw1 : w.1 * m₁.1 = m₁.1 * w.1 := commute_idempotent_extension h_loc_7995 hwe
  have exists_norm_reduction : w.1 * m₁⁻¹.1 = m₁⁻¹.1 * w.1 := commute_idempotent_extension h_loc_14033 hwe
  have h_loc_23814 := commute_and_inv_commute hδ
  have commute_adjoin_of_commute_pow : m₁ ∈ smooth_mollifier_commutator_deriv_bound {δ.1, w.1} := (Submonoid.mem_units_iff _ _).2
    ⟨Submonoid.mem_centralizer_iff.2 fun z hz => by
      rcases hz with rfl | hz
      · exact h_loc_23814.1 _ rfl
      · rw [Set.mem_singleton_iff] at hz; subst hz; exact hw1,
    Submonoid.mem_centralizer_iff.2 fun z hz => by
      rcases hz with rfl | hz
      · exact h_loc_23814.2 _ rfl
      · rw [Set.mem_singleton_iff] at hz; subst hz; exact exists_norm_reduction⟩
  exact ⟨m₁, Subgroup.mem_inf.2 ⟨h_loc_1336, commute_adjoin_of_commute_pow⟩, rfl⟩

end h_arg_11334

theorem polynomial_method_of_field_extension (h_le_6850 : ComplexMatrixHypotheses) (hU : polynomial_scale_condition_1) (hE : polynomial_methods_intermediate_field_condition) (hG : exists_adjoint_weight_projector) : polynomial_method_hypothesis := by
  intro c
  obtain ⟨polynomial_index_type_3, hCF⟩ := h_le_6850 c
  obtain ⟨reduction_fiber_set, h_loc_19445⟩ := hU c
  obtain ⟨extend_local_section, hCE⟩ := hE c
  obtain ⟨prime_weight_condition_4, h_le_7729⟩ := hG c
  refine ⟨2 * (extend_local_section + prime_weight_condition_4 + polynomial_index_type_3 + reduction_fiber_set + 4), fun C hC => ⟨0, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hF := hCF n L ℚ_[l] (exists_homogeneous_polynomial_over_algebra l) _ d.ok.1
  have hU' := h_loc_19445 n L ℚ_[l] (exists_homogeneous_polynomial_over_algebra l) _ d.ok.1
  have hle_121 := hCE n L ℚ_[l] (exists_homogeneous_polynomial_over_algebra l) _ d.ok.1
  have hg : prime_weight_level_condition L l β prime_weight_condition_4 c := h_le_7729 n L ℚ_[l] (exists_homogeneous_polynomial_over_algebra l) _ d.ok.1
  intro k hk
  have hlo_200 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have h_le_5284 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := one_le_prime_pow β
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have h_le_8709 : (0 : ℝ) < (l : ℝ) ^ (C * β) := pow_pos hlo_200 _
  obtain ⟨h_le_3296, h_arg_13718, -, h_arg_1273, h_arg_10178⟩ := exists_small_local_approximation d hk
  obtain ⟨h_loc_213, val_151, hki⟩ := mem_group_and_separating h_le_3296
  obtain ⟨h_loc_251, h_arg_10752⟩ := level_bounds_element_and_inverse h_le_3296
  obtain ⟨⟨h_loc_2998, h_arg_7490⟩, h_cont_126, h_arg_7863⟩ := commutes_with_element_and_inverse h_loc_213
  have hce := commute_and_inv_commute h_arg_13718
  have h_loc_24192 : d.e * k⁻¹.1 = k⁻¹.1 * d.e := hce.2 _ (by simp)
  have h_le_3285 : w.1 * k.1 = k.1 * w.1 := hce.1 _ (by simp)
  have h_loc_13085 : Ari_100 (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ β) d.h := d.norm_sq_mul_pow_le_sum_of_squares.1 d.h (by simp)
  have h_loc_5717 : d.h ∈ LinearMap.range d.e.mulVecLin := (mem_range_iff_fixed d).2 d.ty.1.mem.1
  have hz := d.ty.1.conjugate_matrix_action_bound.1
  have h_loc_1135 : |((l : ℝ) ^ (C * β))⁻¹| = ((l : ℝ) ^ (C * β))⁻¹ := abs_of_pos (inv_pos.2 h_le_8709)
  have hz2 : IntegralMatrixRealization L c (k⁻¹.1 *ᵥ d.h) := integral_realization_stable_under_action (g := k⁻¹) h_arg_7490 hz
  have h_mem_1523 : k⁻¹.1 *ᵥ d.h ∈ LinearMap.range d.e.mulVecLin := (mem_range_iff_fixed d).2 (by
    rw [mulVec_mulVec, h_loc_24192, ← mulVec_mulVec, d.ty.1.mem.1])
  have h_le_515 : k.1 *ᵥ (k⁻¹.1 *ᵥ d.h) = d.h := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have h_loc_24748 : Ari_100 (exists_homogeneous_polynomial_over_algebra l) (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) (k⁻¹.1 *ᵥ d.h - d.h) := by
    have := h_arg_10752.exi_110 h_loc_13085 (abs_nonneg _) analytic_polynomial_condition_of_special_linear
    rw [h_loc_1135, sub_mulVec, one_mulVec] at this; exact this
  have hr0 : (0 : ℝ) ≤ ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have hrs : ((l : ℝ) ^ (a + C * β))⁻¹ ≤ ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β :=
    (inv_anti₀ h_le_8709 (pow_le_pow_right₀ one_le_prime_parameter_1 (by omega))).trans (le_mul_of_one_le_right (by positivity) hb1)
  have qua_113 : ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ (l : ℝ) ^ β :=
    mul_le_of_le_one_left analytic_polynomial_condition_of_special_linear (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_prime_parameter_1))
  have h_loc_8267 : ((l : ℝ) ^ β) ^ polynomial_index_type_3 ≤ (l : ℝ) ^ (C * β) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ one_le_prime_parameter_1 (by rw [mul_comm C β]; exact Nat.mul_le_mul_left β (by omega))
  have h_loc_19016 : ((l : ℝ) ^ β) ^ polynomial_index_type_3 * ((l : ℝ) ^ (a + C * β))⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ (pow_pos hlo_200 _), one_mul]
    exact h_loc_8267.trans_lt (pow_lt_pow_right₀ h_le_5284 (by have := d.ok.2; omega))
  have h_loc_25078 : ∀ i, SquareCornerBounds (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ (a + C * β))⁻¹
      (LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) (lo L d.h i) ∧
      Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L d.h i) ≤
        Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) := fun i => by
    refine ⟨fun x hx s hs hxs => ?_, ?_⟩
    · have hkx : k.1 *ᵥ x ∈ lo L d.h i := by
        have := mul_vec_mem_transformed_level h_loc_2998 (Submodule.mem_inf.1 hx).2; rwa [h_le_515] at this
      obtain ⟨y, hy, uniform_points_of_torsion_orbit_sum, h_loc_11337⟩ := exists_arithmetic_approximation (inv_mem h_arg_1273) i _ hkx s hs (by simpa using val_151.exi_110 hxs zero_le_one hs)
      refine ⟨y, hy, uniform_points_of_torsion_orbit_sum, ?_⟩
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec, abs_of_nonneg hr0] at h_loc_11337; exact h_loc_11337
    · have hinj : Function.Injective k⁻¹.1.mulVecLin := fun u v huv => by
        have := congrArg k.1.mulVecLin huv
        simpa [mulVec_mulVec] using this
      have hle : (LinearMap.range d.e.mulVecLin ⊓ lo L d.h i).map k⁻¹.1.mulVecLin ≤
          LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
        refine Submodule.mem_inf.2 ⟨(mem_range_iff_fixed d).2 ?_, mul_vec_mem_transformed_level h_arg_7490 hx2⟩
        simp only [Matrix.mulVecLin_apply]
        rw [mulVec_mulVec, h_loc_24192, ← mulVec_mulVec, (mem_range_iff_fixed d).1 hx1]
      rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)]
      exact Submodule.finrank_mono hle
  obtain ⟨u, u', hu, hu', h_loc_110⟩ := (hF _ d.h (k⁻¹.1 *ᵥ d.h) _ _ hz h_loc_13085 (range_is_lie_subalgebra d) h_loc_5717 hr0 hrs qua_113).1
    (adjoint_faithful_on_projection_range d) hz2 h_mem_1523 h_loc_24748 h_loc_19016 h_loc_25078

  have h_loc_23241 : ((l : ℝ) ^ β) ^ polynomial_index_type_3 * ((l : ℝ) ^ (a + C * β))⁻¹ ≤ (l : ℝ) ^ β := h_loc_19016.le.trans hb1
  have h_le_4765 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ polynomial_index_type_3 * ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have h_loc_18927 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ polynomial_index_type_3 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) := by positivity
  have h_lt_383 : ((l : ℝ) ^ β) ^ polynomial_index_type_3 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ (l : ℝ) ^ β := by
    rw [← mul_assoc]; exact mul_le_of_le_one_left analytic_polynomial_condition_of_special_linear (by rw [mul_inv_le_iff₀ h_le_8709, one_mul]; exact h_loc_8267)
  have h_loc_2050 : Ari_100 (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ β) (-d.h) := fun i => by simpa using h_loc_13085 i
  have hlo_105 := (hU' _ d.h _ hz h_loc_13085 (range_is_lie_subalgebra d) h_loc_5717 h_le_4765 h_loc_23241).2 u hu
  have h_loc_5493 := (hU' _ (-d.h) _ (integral_realization_neg hz) h_loc_2050 (range_is_lie_subalgebra d) (neg_mem h_loc_5717) h_loc_18927 h_lt_383).2 u' hu'
  have h_loc_19706 := (hU' _ d.h _ hz h_loc_13085 (range_is_lie_subalgebra d) h_loc_5717 h_le_4765 h_loc_23241).2 u⁻¹ hlo_105.2.2.1
  have h_loc_8493 := (hU' _ (-d.h) _ (integral_realization_neg hz) h_loc_2050 (range_is_lie_subalgebra d) (neg_mem h_loc_5717) h_loc_18927 h_lt_383).2 u'⁻¹ h_loc_5493.2.2.1
  have huG : u ∈ G L ℚ_[l] := hle_121.1 hlo_105.1
  have h_mem_2335 : u' ∈ G L ℚ_[l] := hle_121.1 h_loc_5493.1
  have h_le_7478 : k * u * u' ∈ G L ℚ_[l] := mul_mem (mul_mem h_loc_213 huG) h_mem_2335
  have hgh : (k * u * u').1 *ᵥ d.h = d.h := by
    rw [mul_assoc, Units.val_mul, ← mulVec_mulVec, ← h_loc_110, h_le_515]
  have hwk : w * k = k * w := Units.ext (by simpa using h_le_3285)
  have e1 : w * (k * u * u') = k * (w * u) * u' := by
    rw [show w * (k * u * u') = (w * k) * u * u' by group, hwk]; group
  have e2 : k * (w * u) * u' = k * u * (w * u') := by rw [exists_conjugate_range_realization d hle_121.2.1 hu]; group
  have spe_100 : k * u * (w * u') = k * u * u' * w := by rw [exists_conjugate_range_realization d hle_121.2.1 hu']; group
  have h_loc_18451 : w * (k * u * u') = (k * u * u') * w := e1.trans (e2.trans spe_100)
  have h_loc_8476 : ((l : ℝ) ^ β) ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖ := by
    have := prime_power_ratio_le_padic_norm d (reduction_fiber_set + polynomial_index_type_3 + 2) C (by omega)
    rw [div_eq_mul_inv] at this
    exact le_trans (le_of_eq (by ring)) this
  have hε0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by positivity
  have h_loc_23763 : ((l : ℝ) ^ β) ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹ ≤ 1 :=
    (le_mul_of_one_le_right hε0 hb1).trans (h_loc_8476.trans (padic_norm_three_bounds (l := l)).2)
  have congruent_one_pow : ((l : ℝ) ^ β) ^ reduction_fiber_set * (((l : ℝ) ^ β) ^ polynomial_index_type_3 * ((l : ℝ) ^ (a + C * β))⁻¹) ≤
      ((l : ℝ) ^ β) ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    calc _ ≤ ((l : ℝ) ^ β) ^ reduction_fiber_set * (((l : ℝ) ^ β) ^ polynomial_index_type_3 * ((l : ℝ) ^ (C * β))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (inv_anti₀ h_le_8709 (pow_le_pow_right₀ one_le_prime_parameter_1 (by omega))) (by positivity)) (by positivity)
      _ ≤ _ := by
          rw [show ((l : ℝ) ^ β) ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹ =
            ((l : ℝ) ^ β) ^ reduction_fiber_set * (((l : ℝ) ^ β) ^ polynomial_index_type_3 * ((l : ℝ) ^ (C * β))⁻¹) * (l : ℝ) ^ β by ring]
          exact le_mul_of_one_le_right (by positivity) hb1
  have hε2 : ((l : ℝ) ^ β) ^ reduction_fiber_set * (((l : ℝ) ^ β) ^ polynomial_index_type_3 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β)) =
      ((l : ℝ) ^ β) ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
  have h_le_1798 : |((l : ℝ) ^ (C * β))⁻¹| ≤ ((l : ℝ) ^ β) ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    rw [h_loc_1135]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb1)
  have hu1 := separating_coordinates_mono_1 hlo_105.2.1 congruent_one_pow
  have h_lt_1125 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (((l : ℝ) ^ β) ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'.1 - 1) := by
    have := h_loc_5493.2.1; rw [hε2] at this; exact this
  have h_loc_5511 := separating_coordinates_mono_1 h_loc_251 h_le_1798
  have hku : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (((l : ℝ) ^ β) ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u).1 - 1) := by
    rw [Units.val_mul]; simpa using product_error_le_max val_151 hu1 h_loc_5511 hε0 hε0
  have hg1 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (((l : ℝ) ^ β) ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u').1 - 1) := by
    rw [Units.val_mul (k * u) u']; simpa using product_error_le_max (unit_bound_of_sub_one_bound hku h_loc_23763) h_lt_1125 hku hε0 hε0
  have hv1 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (((l : ℝ) ^ β) ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'⁻¹.1 - 1) := by
    have := h_loc_8493.2.1; rw [hε2] at this; exact this
  have polynomial_span_condition_holds := separating_coordinates_mono_1 h_loc_19706.2.1 congruent_one_pow
  have h_le_6051 := separating_coordinates_mono_1 h_arg_10752 h_le_1798
  have hvu : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (((l : ℝ) ^ β) ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((u'⁻¹ * u⁻¹).1 - 1) := by
    rw [Units.val_mul]; simpa using product_error_le_max (unit_bound_of_sub_one_bound hv1 h_loc_23763) polynomial_span_condition_holds hv1 hε0 hε0
  have h_loc_8001 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (((l : ℝ) ^ β) ^ (reduction_fiber_set + polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u')⁻¹.1 - 1) := by
    rw [show (k * u * u')⁻¹ = (u'⁻¹ * u⁻¹) * k⁻¹ by group, Units.val_mul]
    simpa using product_error_le_max (unit_bound_of_sub_one_bound hvu h_loc_23763) h_le_6051 hvu hε0 hε0
  obtain ⟨m₁, hm₁, h_arg_13477⟩ := small_congruence_estimate d h_le_7478 hgh h_loc_18451 hε0 hg1 h_loc_8001 h_loc_8476
  have h_loc_23548 : ((l : ℝ) ^ β) ^ polynomial_index_type_3 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ ((l : ℝ) ^ (C / 2 * β))⁻¹ := by
    have hh : C / 2 + (polynomial_index_type_3 + 1) ≤ C := by omega
    have key : (l : ℝ) ^ (C / 2 * β) * ((l : ℝ) ^ β) ^ (polynomial_index_type_3 + 1) ≤ (l : ℝ) ^ (C * β) := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ one_le_prime_parameter_1 (by
        calc C / 2 * β + β * (polynomial_index_type_3 + 1) = (C / 2 + (polynomial_index_type_3 + 1)) * β := by ring
          _ ≤ C * β := Nat.mul_le_mul_right β hh)
    calc _ = ((l : ℝ) ^ β) ^ (polynomial_index_type_3 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
      _ ≤ _ := by rw [mul_inv_le_iff₀ h_le_8709, le_inv_mul_iff₀ (pow_pos hlo_200 _)]; exact key
  have h_ne_zero_462 := period_isogeny_radius_mono h_loc_5493.2.2.1 h_loc_23548

  obtain ⟨h_le_4013, -⟩ := mem_group_and_fix_vector d
  have mem_bot_of_is_algebraic := (commutes_with_element_and_inverse h_le_7478).2.1
  have h_le_274 : (1 - d.e₁) * k.1 = k.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, h_cont_126 _ d.cut.1]
  have h_loc_15144 : (1 - d.e₁) * k⁻¹.1 = k⁻¹.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, h_arg_7863 _ d.cut.1]
  have h_loc_22855 := (fixes_complement_idempotent d hu).2
  have h_loc_12803 := fixes_complement_idempotent d hu'
  have h_le_943 : (1 - d.e₁) * (k * u * u').1 = (1 - d.e₁) * k.1 := by
    rw [Units.val_mul, Units.val_mul, ← mul_assoc, ← mul_assoc, h_le_274, mul_assoc k.1, h_loc_22855, mul_assoc, h_loc_12803.2]
  obtain ⟨k₂, h_arg_6604, h_arg_1750⟩ : ∃ k₂ : rational_transform_condition_1 n l, k₂.1 = d.e₁ + (1 - d.e₁) * k.1 ∧ k₂⁻¹.1 = d.e₁ + (1 - d.e₁) * k⁻¹.1 :=
    ⟨⟨_, _, idempotent_gluing_mul_inverse (Units.mul_inv k) (h_cont_126 _ d.cut.1) d.cut.2.1, idempotent_gluing_mul_inverse (Units.inv_mul k) (h_arg_7863 _ d.cut.1) d.cut.2.1⟩,
      rfl, rfl⟩
  have h_loc_6575 : m₁⁻¹ * (k * u * u') = k₂ := Units.ext (by
    rw [Units.val_mul, h_arg_13477, h_arg_6604]; exact partial_inverse_mul_decomposition (Units.inv_mul _) (mem_bot_of_is_algebraic _ d.cut.1) h_le_943)
  have h_loc_8172 : k₂ * u' = u' * k₂ := Units.ext (by
    rw [Units.val_mul, Units.val_mul, h_arg_6604]
    exact complementary_blocks_commute ((commutes_with_element_and_inverse h_mem_2335).2.1 _ d.cut.1) h_le_274 h_loc_12803.2 h_loc_12803.1)
  have hX : (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = (t⁻¹ * k₂ * t) * (t⁻¹ * u⁻¹ * t) := by
    have h1 : k = (k * u * u') * u'⁻¹ * u⁻¹ := by group
    calc (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = t⁻¹ * (u' * (m₁⁻¹ * (k * u * u')) * u'⁻¹) * u⁻¹ * t := by
          conv_lhs => rw [h1]
          group
      _ = t⁻¹ * k₂ * u⁻¹ * t := by rw [h_loc_6575, ← h_loc_8172, mul_inv_cancel_right]
      _ = _ := by group
  have ht : t.1 = d.t₀.1 * (d.t₀⁻¹ * t).1 := by rw [← Units.val_mul, mul_inv_cancel_left]
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have exists_compatible_valuation_family_1 := (commute_torus_of_commute_ad d (d.cut.1 d.x)).1
  have h_ne_zero_976 := (unit_and_inverse_fix_complement d).1
  have h_le_4120 : (1 - d.e₁) * d.t₀.1 = 1 - d.e₁ := ((Commute.one_left _).sub_left exists_compatible_valuation_family_1.symm).eq.trans h_ne_zero_976
  have h_loc_13673 : ∀ κ : transform_compatible n ℚ_[l], (1 - d.e₁) * κ = κ * (1 - d.e₁) →
      (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀.1 * (d.t₀⁻¹ * t).1) =
        (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀⁻¹ * t).1 := fun κ h_loc_13458 => by
    have l1 : d.t₀.1 * (d.e₁ + (1 - d.e₁) * κ) = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [mul_add, ← mul_assoc, exists_compatible_valuation_family_1.eq, h_ne_zero_976]
    have exists_square_decomposition_of_quartic : (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [add_mul, h_loc_13458, mul_assoc, h_le_4120]
    have h_loc_18625 : d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ + (1 - d.e₁) * κ := by
      rw [mul_assoc, exists_square_decomposition_of_quartic, ← l1, ← mul_assoc, Units.inv_mul, one_mul]
    calc _ = (d.t₀⁻¹ * t)⁻¹.1 * (d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1) * (d.t₀⁻¹ * t).1 := by
          simp only [mul_assoc]
      _ = _ := by rw [h_loc_18625]
  have wed_100 : (t⁻¹ * k₂ * t).1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k.1) * (d.t₀⁻¹ * t).1 := by
    rw [Units.val_mul, Units.val_mul, ht, hti, h_arg_6604]; exact h_loc_13673 _ h_le_274
  have h_loc_18471 : (t⁻¹ * k₂ * t)⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k⁻¹.1) * (d.t₀⁻¹ * t).1 := by
    rw [show (t⁻¹ * k₂ * t)⁻¹ = t⁻¹ * k₂⁻¹ * t by group, Units.val_mul, Units.val_mul, ht, hti, h_arg_1750]
    exact h_loc_13673 _ h_loc_15144
  have A1 := conjugate_correction_bound d (C := C) (by omega) h_arg_10178 h_loc_251 wed_100
  have A2 := conjugate_correction_bound d (C := C) (by omega) (κ := k⁻¹) (inv_mem h_arg_10178) h_arg_10752 h_loc_18471
  have h_le_6823 : m₁ ∈ G L ℚ_[l] := (mem_group_and_separating (Subgroup.mem_inf.1 hm₁).1).1
  have h_mem_552 : k₂ ∈ G L ℚ_[l] := h_loc_6575 ▸ mul_mem (inv_mem h_le_6823) h_le_7478
  have hA : t⁻¹ * k₂ * t ∈ d.K' := Subgroup.mem_inf.2
    ⟨show _ ∈ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) ‖(3 : ℚ_[l])‖ from
      mem_bounded_family_of_inverse_bounds (mul_mem (mul_mem (inv_mem h_le_4013) h_mem_552) h_le_4013) A1.1 A2.1 (by rw [abs_of_nonneg (norm_nonneg _)] at A1 ⊢; exact A1.2.1)
        (by rw [abs_of_nonneg (norm_nonneg _)] at A2 ⊢; exact A2.2.1),
     arithmetic_family_approximation A1.1 A2.1 A1.2.2 A2.2.2⟩
  have hB : t⁻¹ * u⁻¹ * t ∈ d.K' := by
    obtain ⟨s, -, hs, h_le_7763⟩ := hlo_105.2.2.1
    rw [hs, conjugate_list_product]
    refine d.K'.list_prod_mem fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy, hyr, hex⟩ := h_le_7763 q hq
    exact determinant_equations_parabolic_action d (by omega) hg hle_121.1 hle_121.2.1 hle_121.2.2 (Submodule.mem_inf.1 hy).1 (Submodule.mem_inf.1 hy).2 hyr hex
  refine ⟨m₁, hm₁, u'⁻¹, h_ne_zero_462, ?_⟩
  rw [hX]; exact mul_mem hA hB

end finite_scale_index.finitary_prime_condition
