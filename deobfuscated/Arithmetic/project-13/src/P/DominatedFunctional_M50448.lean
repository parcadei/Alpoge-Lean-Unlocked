import P.EtaleSolution_M04379
import P.ExistsCommonNumberField_M31033

noncomputable section
namespace w_arith.RelativeForm_1
open Polynomial NumberField Module w_arith.One w_arith.AllDegreesForm_1
open AbcStatement_1 (ht logarithmicRadical_1)

def DominatedFunctional {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] (ι : A →+* B)
    (W : FinitePlace B)
    (w : FinitePlace A) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ z, W (ι z) = w z ^ m

def embedding_matrix_value {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    [Field L]
    [Algebra k L] {d s : ℕ} (x₀ : F) (ψ : Fin s → F →ₐ[k] L) (v : Matrix (Fin s) (Fin d) k) : L :=
  (Matrix.of fun b a => ψ a (finsum_over_fiber_eq_base_add_ite x₀ (v b))).det

open Classical in
def finite_place_contribution {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) (e : FinitePlace F → ℤ)
    (P : FinitePlace F) : ℝ :=
  if P (d.factorial : F) = 1 then
    ((e P : ℝ) - 1 + if P x₀ = 1 ∧ P (1 - x₀) = 1 then 0 else 1) * Real.log
        (Ideal.absNorm P.maximalIdeal.asIdeal)
  else e P * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) + d * Real.log (4 * d * 4 ^ d) -
    d * Real.log (P (d.factorial : F))

def finite_place_log_height_condition (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ) (x₀ : F)
    (local_log_height : FinitePlace F → ℝ) : Prop :=
  ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), height_one_prime_extension_condition P w →
    (∀ t : k, ∃ γ, matrix_orbit_condition (projective_coefficient_polynomial k d x₀) (t • u) γ) → w c ≤
        Ideal.absNorm w.maximalIdeal.asIdeal →
    (∀ f ∈ tuple_to_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f ≠ 0 →
      w (extended_substitution (projective_coefficient_polynomial k d x₀) u f -
        c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f)) ≤ 1) →
    P (finsum_over_fiber_eq_base_add_ite x₀ u) ≤ Real.exp (local_log_height P) * min (P x₀) (P (1 - x₀))

def coordinate_matrix_relation (k : Type) {F ι : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d s e : ℕ)
    (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k) : Prop :=
  finrank k F = d ∧ x₀ ≠ 0 ∧ x₀ ≠ 1 ∧ LinearIndependent k v.row ∧
  (∀ c : Fin s → k, ∃ γ, matrix_orbit_condition (projective_coefficient_polynomial k d x₀) (fun l => ∑ b, c b * v b l) γ) ∧
  ∀ f ∈ tuple_to_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f ∧
      ∀ b, V b l / x l = extended_substitution (projective_coefficient_polynomial k d x₀) (v b) f

def finite_place_restriction : Prop := ∀ (A B : Type) [Field A] [NumberField A] [Field B] [NumberField B]
    (ι : A →+* B),
  (∀ W : FinitePlace B, ∃ w, DominatedFunctional ι W w) ∧ (∀ W w w', DominatedFunctional ι W w → DominatedFunctional ι W w' → w = w') ∧
    ∀ w : FinitePlace A, ∃ π : A, order w π = 1

def finite_place_order_formula_and_gap : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlace F),
  (∀ z : F, z ≠ 0 → P z = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z)) ∧
    ∀ y z : F, z ≠ 0 → P y < P z → P y * Ideal.absNorm P.maximalIdeal.asIdeal ≤ P z

def residue_prime_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlace F), ∃ q : ℕ,
    q.Prime ∧ P q < 1 ∧
  (∀ m : ℕ, ¬ q ∣ m → P m = 1) ∧ (q : ℝ) ≤ Ideal.absNorm P.maximalIdeal.asIdeal

def number_field_log_product_formula_2 : Prop := ∀ (L : Type) [Field L] [NumberField L] (M : L), M ≠ 0 →
  ∑ W : InfinitePlace L, W.mult * Real.log (W M) + ∑ᶠ W : FinitePlace L, Real.log (W M) = 0

def archimedean_bound_condition : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
  (below : FinitePlace L → FinitePlace F) (m : FinitePlace L → ℕ) (f : FinitePlace F → ℝ),
  (∀ v, ∃ t : Finset (FinitePlace L), (∀ W, W ∈ t ↔ below W = v) ∧ finrank ℚ F * ∑ W ∈ t, m W =
      finrank ℚ L) →
  (Function.support f).Finite →
    (finrank ℚ F : ℝ) * ∑ᶠ W, (m W : ℝ) * f (below W) = finrank ℚ L * ∑ᶠ v, f v

def finite_place_height_bound : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F) (P : FinitePlace F) (w : FinitePlace k) (π : k) (u : Fin d → k) (c : k) (e : ℕ),
      finrank k F = d →
  x₀ ≠ 0 → x₀ ≠ 1 → height_one_prime_extension_condition P w → order w π = 1 →
      (∀ t : k, ∃ γ, matrix_orbit_condition (projective_coefficient_polynomial k d x₀) (t • u) γ) →
  w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
  (∀ f ∈ tuple_to_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f ≠ 0 →
    w (extended_substitution (projective_coefficient_polynomial k d x₀) u f -
      c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) f)) ≤ 1) →
  P (finsum_over_fiber_eq_base_add_ite x₀ u) * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P (finsum_over_fiber_eq_base_add_ite x₀ u) * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧
        (P x₀ = 1 → P (finsum_over_fiber_eq_base_add_ite x₀ u) * P (algebraMap k F π) < 1)

def finite_place_exponent_condition (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    (e : FinitePlace F → ℤ) : Prop :=
  ∀ P, ∃ (w : FinitePlace k) (π : k), height_one_prime_extension_condition P w ∧ order w π = 1 ∧
      order P (algebraMap k F π) = e P

def dominated_functional_archimedean_bound : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ) (s : Finset (FinitePlace F)), finite_place_exponent_condition k e →
    ∑ P ∈ s.filter (fun P => P (d.factorial : F) ≠ 1), finite_place_contribution d x₀ e P ≤
        finrank ℚ F * (10 * (d + 1) ^ 3)

def local_height_comparison : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ) (s : Finset (FinitePlace F)), x₀ ≠ 0 → x₀ ≠ 1 →
      finite_place_exponent_condition k e →
    ∑ P ∈ s.filter (fun P => P (d.factorial : F) = 1), finite_place_contribution d x₀ e P ≤
        finrank ℚ F * (logarithmicRadical_1 x₀ + log_discriminant F)

def global_height_condition_2 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ), x₀ ≠ 0 → x₀ ≠ 1 → finite_place_exponent_condition k e →
    (Function.support (finite_place_contribution d x₀ e)).Finite

def local_polynomial_reduction : Prop := finite_place_restriction → finite_place_order_formula_and_gap → residue_prime_bound → finite_place_height_bound → dominated_functional_archimedean_bound → local_height_comparison →
    global_height_condition_2 →
  finsum_over_fiber_local_height_bound

def absolute_value_hypothesis_1 : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (s : ℕ)
    (N : Matrix (Fin s) (Fin s) L)
  (b : Fin s → ℝ), IsNonarchimedean v → (∀ a a', v (N a a') ≤ b a') → v N.det ≤ ∏ a', b a'

def height_approximation_condition : Prop := ∀ (k F L ι : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) k)
      (x : ι → k)
  (V : Matrix (Fin s) ι k) (ψ : Fin s → F →ₐ[k] L) (local_log_height : FinitePlace F → ℝ) (W : FinitePlace L)
  (w : FinitePlace k)
  (P : Fin s → FinitePlace F) (m : Fin s → ℕ) (C : Matrix (Fin s) (Fin s) k),
      coordinate_matrix_relation k d s e x₀ v x V →
  finite_place_log_height_condition k d x₀ local_log_height → DominatedFunctional (algebraMap k L) W w → (∀ a z, W (ψ a z) = P a z ^ m a) →
  (∀ a, finite_place_vector_condition w x ((C * V) a)) →
    W (embedding_matrix_value x₀ ψ (C * v)) ≤ ∏ a, (Real.exp (local_log_height (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a

def absolute_value_height_bound_2 : Prop := ∀ (k F L ι : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) k)
      (x : ι → k)
  (V : Matrix (Fin s) ι k) (ψ : Fin s → F →ₐ[k] L) (W : InfinitePlace L)
  (C : Matrix (Fin s) (Fin s) k),
  coordinate_matrix_relation k d s e x₀ v x V → (∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) →
    W (embedding_matrix_value x₀ ψ (C * v)) ≤
      s.factorial * (4 * d * 4 ^ d) ^ (d * s) * ∏ a, min (W (ψ a x₀)) (W (1 - ψ a x₀))

def height_uniformity_condition : Prop := ∀ (k L σ ι : Type) [Field k] [NumberField k] [Field L] [NumberField L]
    [Algebra k L]
  [Fintype σ] [DecidableEq σ] (x : ι → k) (V : Matrix σ ι k) (M : L) (β : FinitePlace L → ℝ)
  (β' : InfinitePlace L → ℝ) (G : ℝ), M ≠ 0 → (Function.support β).Finite →
  (∀ C : Matrix σ σ k, C.det ≠ 0 →
    (∀ (w : FinitePlace k) (W : FinitePlace L), DominatedFunctional (algebraMap k L) W w →
        (∀ a, finite_place_vector_condition w x ((C * V) a)) →
      β W ≤ -Real.log (W (algebraMap k L C.det * M))) ∧
    ∀ W : InfinitePlace L, (∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) →
      β' W ≤ -Real.log (W (algebraMap k L C.det * M))) →
  finrank ℚ L * G ≤ ∑ᶠ W, β W + ∑ W, W.mult * β' W → matrix_coordinate_bound x V G

def number_field_height_estimate_3 : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (s : ℕ) (x₀ : F) (ψ : Fin s → F →ₐ[k] L)
      (local_log_height : FinitePlace F → ℝ)
  (S : Finset (FinitePlace F)) (B : ℝ) (below : Fin s → FinitePlace L → FinitePlace F)
  (m : Fin s → FinitePlace L → ℕ),
  x₀ ≠ 0 → x₀ ≠ 1 → (∀ P ∉ S, local_log_height P = 0) → ∑ P ∈ S, local_log_height P ≤ B →
  (∀ a W, 0 < m a W ∧ ∀ z, W (ψ a z) = below a W z ^ m a W) →
  (∀ a v, ∃ t : Finset (FinitePlace L), (∀ W, W ∈ t ↔ below a W = v) ∧
    finrank ℚ F * ∑ W ∈ t, m a W = finrank ℚ L) →
  ∑ᶠ W, ∑ a, (m a W : ℝ) * (local_log_height (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) +
      ∑ W : InfinitePlace L, W.mult * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) ≤
    s * finrank ℚ L * (B / finrank ℚ F + 2 - ht x₀)

def log_factorial_estimate_1 : Prop := ∀ d s : ℕ, s ≤ d →
  s * (2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d)) + Real.log s.factorial ≤
      degree_cutoff d

def number_ring_arithmetic_condition_1 : Prop := fiber_sum_number_field_height_bound → fiber_sum_absolute_value_condition → finsum_over_fiber_local_height_bound → height_approximation_condition → absolute_value_height_bound_2 →
    height_uniformity_condition →
  number_field_height_estimate_3 → log_factorial_estimate_1 → fiber_sum_absolute_value_comparison

def absolute_value_condition_16 : Prop := place_norm_bound → finite_place_order_formula_and_gap → finite_place_height_bound
def number_field_absolute_value_condition_5 : Prop := ramification_log_norm_sum_bound → local_height_comparison
def field_estimate_of_dedekind_bound : Prop := ramification_log_norm_sum_bound → global_height_condition_2
def height_approximation_of_finite_place_restriction : Prop := absolute_value_hypothesis_1 → finite_place_restriction → height_approximation_condition
def prime_family_matrix_estimate : Prop := place_norm_bound → w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests.det_bound_of_column_bounds → absolute_value_height_bound_2
def relative_matrix_estimate : Prop := fiber_sum_absolute_value_condition → number_field_log_product_formula_2 → archimedean_bound_condition → height_uniformity_condition
def relative_form_estimate_1 : Prop := fiber_sum_absolute_value_condition → archimedean_bound_condition → log_min_height_bound → number_field_height_estimate_3

end w_arith.RelativeForm_1

end

noncomputable section
namespace w_arith.RelativeForm_1
open NumberField Module

theorem scaled_interval_sum : archimedean_bound_condition := by
  classical
  intro F L _ _ _ _ below m f hlo_133 hf
  choose t ht hsum using hlo_133
  have hsupp : Function.support (fun W => (m W : ℝ) * f (below W)) ⊆ ↑(hf.toFinset.biUnion t) := by
    intro W hW
    have eva_108 : f (below W) ≠ 0 := right_ne_zero_of_mul hW
    rw [Finset.coe_biUnion]
    exact Set.mem_biUnion (hf.mem_toFinset.2 eva_108) ((ht _ W).2 rfl)
  have hdisj : (↑hf.toFinset : Set (FinitePlace F)).PairwiseDisjoint t := by
    intro v _ v' _ hvv'
    rw [Function.onFun, Finset.disjoint_left]
    intro W h h'
    exact hvv' (((ht v W).1 h).symm.trans ((ht v' W).1 h'))
  rw [finsum_eq_sum_of_support_subset _ hsupp,
    finsum_eq_sum_of_support_subset f (fun v wed_100 => hf.mem_toFinset.2 wed_100),
    Finset.sum_biUnion hdisj, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hcast : (finrank ℚ F : ℝ) * ∑ W ∈ t v, (m W : ℝ) = finrank ℚ L := by
    exact_mod_cast hsum v
  rw [Finset.sum_congr rfl fun W hW => by rw [(ht v W).1 hW], ← Finset.sum_mul, ← mul_assoc, hcast]

end w_arith.RelativeForm_1

end

noncomputable section
namespace w_arith.RelativeForm_1
open NumberField Module
open AbcStatement_1 (ht)

namespace relative_form_estimate_1

theorem finite_support_log_min {F : Type} [Field F] [NumberField F] {y : F} (h0 : y ≠ 0)
    (h1 : y ≠ 1) :
    (Function.support fun P : FinitePlace F => Real.log (min (P y) (P (1 - y)))).Finite := by
  refine ((FinitePlace.hasFiniteMulSupport h0).union
    (FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr (Ne.symm h1)))).subset ?_
  intro P hP
  by_contra hn
  simp only [Set.mem_union, Function.mem_mulSupport, not_or, not_not] at hn
  apply hP
  simp [hn.1, hn.2]

theorem finite_place_fiber_sum {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    (below : FinitePlace L → FinitePlace F) (m : FinitePlace L → ℕ) (g : FinitePlace F → ℝ)
    (hlo_133 : ∀ v, ∃ t : Finset (FinitePlace L), ∀ W, W ∈ t ↔ below W = v)
    (hg : (Function.support g).Finite) :
    (Function.support fun W => (m W : ℝ) * g (below W)).Finite := by
  refine (hg.preimage' (f := below) fun v _ => ?_).subset ?_
  · obtain ⟨t, ht⟩ := hlo_133 v
    exact t.finite_toSet.subset fun W hW => (ht W).mpr hW
  · intro W hW
    exact right_ne_zero_of_mul hW

end relative_form_estimate_1

open relative_form_estimate_1 in
theorem relative_form_bound : relative_form_estimate_1 := by
  intro h_loc_11310 hCS h_arg_8988 k F L _ _ _ _ _ _ _ _ s x₀ ψ local_log_height S B below m h0 h1 hS hB _ hlo_133
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set g : FinitePlace F → ℝ := fun P => local_log_height P + Real.log (min (P x₀) (P (1 - x₀))) with h_arg_10410
  set h : InfinitePlace F → ℝ := fun v => Real.log (min (v x₀) (v (1 - x₀))) with h_loc_9194
  have h_le_3117 : (Function.support local_log_height).Finite :=
    S.finite_toSet.subset fun P hP => by_contra fun hn => hP (hS P hn)
  have h_finite_119 : (Function.support g).Finite :=
    (h_le_3117.union (finite_support_log_min h0 h1)).subset (Function.support_add _ _)
  have h_loc_10920 : ∑ᶠ P, local_log_height P = ∑ P ∈ S, local_log_height P :=
    finsum_eq_sum_of_support_subset _ fun P hP => by_contra fun hn => hP (hS P hn)
  have h_le_7669 : ∑ᶠ P, g P ≤ B + ∑ᶠ P : FinitePlace F, Real.log (min (P x₀) (P (1 - x₀))) := by
    rw [h_arg_10410, finsum_add_distrib h_le_3117 (finite_support_log_min h0 h1), h_loc_10920]
    linarith
  have hcusp := h_arg_8988 F x₀ h0 h1
  have hcol : ∀ a, (finrank ℚ F : ℝ) * (∑ᶠ W, (m a W : ℝ) * g (below a W) +
      ∑ W : InfinitePlace L, W.mult * h (W.comap (ψ a).toRingHom)) ≤
        finrank ℚ L * (B + finrank ℚ F * (2 - ht x₀)) := by
    intro a
    have hfin := hCS F L (below a) (m a) g (hlo_133 a) h_finite_119
    have hinf := (h_loc_11310 F L (ψ a).toRingHom).2 h
    rw [mul_add, hfin, hinf, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * h w =
        ∑ w : InfinitePlace F, w.mult * Real.log (min (w x₀) (w (1 - x₀))) := rfl
    linarith
  have hswap : ∑ᶠ W, ∑ a, (m a W : ℝ) * g (below a W) = ∑ a, ∑ᶠ W, (m a W : ℝ) * g (below a W) :=
    finsum_sum_comm _ _ fun a _ => finite_place_fiber_sum (below a) (m a) g
      (fun v => (hlo_133 a v).imp fun t ht => ht.1) h_finite_119
  have h_loc_20107 : ∑ W : InfinitePlace L, W.mult * ∑ a,
      Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) =
      ∑ a, ∑ W : InfinitePlace L, W.mult * h (W.comap (ψ a).toRingHom) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [h_loc_9194, InfinitePlace.comap_apply]
  have hLHS : ∑ᶠ W, ∑ a, (m a W : ℝ) * (local_log_height (below a W) + Real.log
      (min (below a W x₀) (below a W (1 - x₀)))) +
      ∑ W : InfinitePlace L, W.mult * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) =
        ∑ a, (∑ᶠ W, (m a W : ℝ) * g (below a W) + ∑ W : InfinitePlace L,
            W.mult * h (W.comap (ψ a).toRingHom)) := by
    rw [hswap, h_loc_20107, Finset.sum_add_distrib]
  rw [hLHS]
  have key : (finrank ℚ F : ℝ) * ∑ a, (∑ᶠ W, (m a W : ℝ) * g (below a W) +
      ∑ W : InfinitePlace L, W.mult * h (W.comap (ψ a).toRingHom)) ≤
        (finrank ℚ F : ℝ) * (s * finrank ℚ L * (B / finrank ℚ F + 2 - ht x₀)) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _a : Fin s, (finrank ℚ L : ℝ) * (B + finrank ℚ F * (2 - ht x₀)) :=
          Finset.sum_le_sum fun a _ => hcol a
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
  exact le_of_mul_le_mul_left key hF

end w_arith.RelativeForm_1

end

namespace w_arith.RelativeForm_1

theorem absolute_value_matrix_bound_1 : absolute_value_hypothesis_1 := by
  intro L _ v s N b wed_100 hN
  classical
  rw [Matrix.det_apply']
  obtain ⟨σ, -, hσ⟩ := wed_100.finset_image_add_of_nonempty
    (fun σ : Equiv.Perm (Fin s) => ((Equiv.Perm.sign σ : ℤ) : L) * ∏ i, N (σ i) i)
        Finset.univ_nonempty
  refine hσ.trans ?_
  have h_loc_25190 : v ((Equiv.Perm.sign σ : ℤ) : L) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [map_mul, h_loc_25190, one_mul, map_prod]
  gcongr with i
  exact hN _ _

end w_arith.RelativeForm_1

noncomputable section
namespace w_arith.RelativeForm_1
open NumberField

namespace number_field_log_product_formula_2

theorem log_finprod_finite_places {L : Type} [Field L] [NumberField L] {M : L} (hM : M ≠ 0) :
    Real.log (∏ᶠ W : FinitePlace L, W M) = ∑ᶠ W : FinitePlace L, Real.log (W M) := by
  have hfin : (Function.mulSupport fun W : FinitePlace L => W M).Finite :=
    FinitePlace.hasFiniteMulSupport hM
  have hsub : (Function.support fun W : FinitePlace L => Real.log (W M)) ⊆ hfin.toFinset := by
    intro W hW
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport]
    intro h1
    exact hW (by simp [h1])
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (by simp),
    finsum_eq_sum_of_support_subset _ hsub,
    Real.log_prod]
  intro W _
  exact (map_ne_zero W).mpr hM

end number_field_log_product_formula_2

theorem log_product_formula : number_field_log_product_formula_2 := by
  intro L _ _ M hM
  have h := NumberField.prod_abs_eq_one hM
  have hinf : ∀ W : InfinitePlace L, W M ^ W.mult ≠ 0 := fun W =>
    pow_ne_zero _ (by simpa using hM)
  have hfin : (∏ᶠ W : FinitePlace L, W M) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact zero_ne_one h
  have exh_100 := congrArg Real.log h
  rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun W _ => hinf W) hfin,
    Real.log_prod (fun W _ => hinf W), number_field_log_product_formula_2.log_finprod_finite_places hM] at exh_100
  simpa [Real.log_pow] using exh_100

end w_arith.RelativeForm_1

end
