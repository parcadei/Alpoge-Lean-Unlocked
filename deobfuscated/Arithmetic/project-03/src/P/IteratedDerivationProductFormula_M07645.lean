module
public import P.ExistsBoundedHomogeneousReduction_M48012

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {ι : Type} [DecidableEq ι]
  {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)} {Y : GermEmbedding P}

private lemma rat_smul_mem_subalgebra_1 (S : Subalgebra P.L Y.E) (q : ℚ) {g : Y.E} (hg : g ∈ S) : q • g ∈ S := by
  have h : q • g = (q : P.L) • g := by
    rw [Rat.smul_def, Algebra.smul_def, map_ratCast]
  rw [h]
  exact S.smul_mem hg _

private lemma coordinate_power_induction (l : ι) (n : ℕ) {p : Y.E → Prop} (hpd : ∀ g, p g → p (Y.pd (.inr l) g))
    (hq : ∀ (q : ℚ) g, p g → p (q • g))
    (h0 : p (Y.kernel (.inr l) - ∑ j, derivation_embedding_entry P l j • Y.kernel (.inl j))) : p (Y.coordinate_pow_mem_of_homogeneous_system l n) := by
  unfold GermEmbedding.coordinate_pow_mem_of_homogeneous_system
  exact hq _ _ (Function.Iterate.rec p h0 hpd n)

private lemma homogeneous_coordinate_mem (S : Subalgebra P.L Y.E) (l : ι) (n : ℕ) (hst : ∀ f ∈ S, Y.pd (.inr l) f ∈ S)
    (hl : Y.kernel (.inr l) ∈ S) (hj : ∀ j, Y.kernel (.inl j) ∈ S) : Y.coordinate_pow_mem_of_homogeneous_system l n ∈ S :=
  coordinate_power_induction l n (p := (· ∈ S)) hst (fun q _ hg => rat_smul_mem_subalgebra_1 S q hg)
    (S.sub_mem hl (S.sum_mem fun j _ => S.smul_mem (hj j) _))

private lemma kernel_mem_of_ne (𝒪 : MarkedSubalgebraFamily Y) {p q : 𝓑.sta_100 ⊕ ι} (h : q ≠ p) : Y.kernel q ∈ 𝒪.O (𝒪.pt p) :=
  𝒪.adjoin_mem q _ (fun e => h (𝒪.pt.injective e).symm) (𝒪.coordinate_map_ne_zero p)

private lemma kernel_product_mem_local_ring (𝒪 : MarkedSubalgebraFamily Y) (p q : 𝓑.sta_100 ⊕ ι) :
    Y.exists_bounded_homogeneous_reduction p * Y.kernel q ∈ 𝒪.O (𝒪.pt p) := by
  by_cases h : q = p
  · subst h
    have e : Y.exists_bounded_homogeneous_reduction q * Y.kernel q = Y.exists_bounded_homogeneous_reduction q * (Y.kernel q - (Y.exists_bounded_homogeneous_reduction q)⁻¹) + 1 := by
      rw [mul_sub, mul_inv_cancel₀ (𝒪.homogeneous_reduction_ne_zero_1 q)]; ring
    rw [e]
    exact add_mem (mul_mem (𝒪.coord_mem_local_ring q) (𝒪.kernel_sub_inv_mem q)) (one_mem _)
  · exact mul_mem (𝒪.coord_mem_local_ring p) (kernel_mem_of_ne 𝒪 h)

private lemma right_coordinate_derivative_neg_one (i : ι) : Y.pd (.inr i) (Y.exists_bounded_homogeneous_reduction (.inr i)) = -1 := by
  simp [GermEmbedding.exists_bounded_homogeneous_reduction, Y.partial_y_eq_zero, Y.pd_algebra_map, P.partial_coordinate, 𝓑.derivation_eq]

private lemma partial_derivative_coordinate (i : ι) (j : 𝓑.sta_100) : Y.pd (.inr i) (Y.exists_bounded_homogeneous_reduction (.inl j)) = 0 := by
  simp [GermEmbedding.exists_bounded_homogeneous_reduction, Y.partial_y_eq_zero, Y.pd_algebra_map, P.partial_coordinate]

private lemma iterated_derivation_product_formula (D : Derivation k Y.E Y.E) (n : ℕ) (a b : Y.E) :
    (⇑D)^[n] (a + b) = (⇑D)^[n] a + (⇑D)^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

private lemma right_inverse_power_derivative (i : ι) (n : ℕ) :
    (Y.pd (.inr i))^[n] (Y.exists_bounded_homogeneous_reduction (.inr i))⁻¹ = n.factorial • (Y.exists_bounded_homogeneous_reduction (.inr i))⁻¹ ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_nsmul, Derivation.leibniz_pow, Derivation.leibniz_inv,
      right_coordinate_derivative_neg_one]
    simp only [Nat.factorial_succ, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.add_sub_cancel, Nat.cast_succ]
    ring

private lemma embedded_basis_matrix [CharZero k] (hF : reduced_period_basis_and_differential_laws) (hG : absolute_value_valuation_compatibility_13) :
    (Matrix.of fun j b => exi_110 P (.inl j) b).det ≠ 0 :=
  hG k K 𝓑.D (𝓑.sta_100 ⊕ ι) 𝓑.sta_100 P ⟨Sum.inl, Sum.inl_injective⟩ 𝓑.s (hF k K 𝓑).1

private lemma derivation_entry_eq_vec_mul_inverse (l : ι) (j : 𝓑.sta_100) :
    derivation_embedding_entry P l j = Matrix.vecMul (exi_110 P (.inr l)) (Matrix.of fun j b => exi_110 P (.inl j) b)⁻¹ j := by
  simp only [derivation_embedding_entry, Matrix.vecMul, dotProduct]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  simp [exists_integral_curve_on_compact, P.partial_coordinate, 𝓑.derivation_eq]

private lemma left_right_reduction_eq [CharZero k] (hF : reduced_period_basis_and_differential_laws) (hG : absolute_value_valuation_compatibility_13) (l : ι) :
    ∑ j, derivation_embedding_entry P l j • exi_110 P (.inl j) = exi_110 P (.inr l) := by
  have h : Matrix.vecMul (Matrix.vecMul (exi_110 P (.inr l)) (Matrix.of fun j b => exi_110 P (.inl j) b)⁻¹)
      (Matrix.of fun j b => exi_110 P (.inl j) b) = exi_110 P (.inr l) := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (embedded_basis_matrix hF hG)),
      Matrix.vecMul_one]
  funext b
  rw [← congrFun h b]
  simp [Matrix.vecMul, dotProduct, derivation_entry_eq_vec_mul_inverse, Finset.sum_apply]

private lemma sum_smul_eq_linear_combination {M : Type} [AddCommGroup M] [Module P.L M] (v : 𝓑.sta_100 ⊕ ι → M)
    (r : 𝓑.sta_100 ⊕ ι →₀ P.L) : (r.sum fun p c => c • v p) = Finsupp.linearCombination P.L v r :=
  (Finsupp.linearCombination_apply _ _).symm

private lemma weighted_kernel_mem_at_infinity [CharZero k] (hF : reduced_period_basis_and_differential_laws) (hG : absolute_value_valuation_compatibility_13) (𝒪 : MarkedSubalgebraFamily Y) (l : ι) :
    Y.kernel (.inr l) - ∑ j, derivation_embedding_entry P l j • Y.kernel (.inl j) ∈ 𝒪.O 𝒪.inf := by
  have h := 𝒪.sum_mem_iff_reduction_eq_zero (Finsupp.single (.inr l) 1 - ∑ j, Finsupp.single (.inl j) (derivation_embedding_entry P l j))
  rw [sum_smul_eq_linear_combination, sum_smul_eq_linear_combination] at h
  simp only [map_sub, map_sum, Finsupp.linearCombination_single, one_smul] at h
  exact h.2 (sub_eq_zero.mpr (left_right_reduction_eq hF hG l).symm)

private lemma indexed_coefficient_regular (𝒪 : MarkedSubalgebraFamily Y) (l : ι) (n : ℕ) (i : ι) :
    Y.indexed_field_coefficient l n i ∈ 𝒪.O (𝒪.pt (.inr i)) := by
  have hj : ∀ j, Y.kernel (.inl j) ∈ 𝒪.O (𝒪.pt (.inr i)) := fun j => kernel_mem_of_ne 𝒪 Sum.inl_ne_inr
  by_cases hl : l = i
  · subst hl
    set A := Y.kernel (.inr l) - (Y.exists_bounded_homogeneous_reduction (.inr l))⁻¹ - ∑ j, derivation_embedding_entry P l j • Y.kernel (.inl j)
    have hA : (Y.pd (.inr l))^[n] A ∈ 𝒪.O (𝒪.pt (.inr l)) :=
      Function.Iterate.rec (· ∈ 𝒪.O (𝒪.pt (.inr l)))
        (sub_mem (𝒪.kernel_sub_inv_mem _) (sum_mem fun j _ => Subalgebra.smul_mem _ (hj j) _))
        (fun g hg => 𝒪.der_100 _ _ g hg) n
    have key : Y.indexed_field_coefficient l n l = ((n.factorial : ℚ)⁻¹) • (Y.pd (.inr l))^[n] A := by
      have hs : Y.kernel (.inr l) - ∑ j, derivation_embedding_entry P l j • Y.kernel (.inl j) = A + (Y.exists_bounded_homogeneous_reduction (.inr l))⁻¹ := by
        simp only [A]; abel
      simp only [GermEmbedding.indexed_field_coefficient, ↓reduceIte]
      unfold GermEmbedding.coordinate_pow_mem_of_homogeneous_system
      rw [hs, iterated_derivation_product_formula, right_inverse_power_derivative, smul_add, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_smul, add_sub_cancel_right]
    rw [key]
    exact rat_smul_mem_subalgebra_1 _ _ hA
  · have e : Y.indexed_field_coefficient l n i = Y.coordinate_pow_mem_of_homogeneous_system l n := by simp [GermEmbedding.indexed_field_coefficient, hl]
    rw [e]
    exact homogeneous_coordinate_mem _ l n (fun f hf => 𝒪.der_100 _ _ f hf) (kernel_mem_of_ne 𝒪 (by simpa using hl)) hj

private lemma coordinate_power_mem_of_unmarked [CharZero k] (hF : reduced_period_basis_and_differential_laws) (hG : absolute_value_valuation_compatibility_13) (𝒪 : MarkedSubalgebraFamily Y) (l : ι) (n : ℕ)
    (v : 𝒪.Λ) (wed_100 : v ∉ Set.range 𝒪.pt) : Y.coordinate_pow_mem_of_homogeneous_system l n ∈ 𝒪.O v := by
  by_cases hinf : v = 𝒪.inf
  · subst hinf
    exact coordinate_power_induction l n (p := (· ∈ 𝒪.O 𝒪.inf)) (fun f hf => 𝒪.der_100 _ _ f hf)
      (fun q _ hg => rat_smul_mem_subalgebra_1 _ q hg) (weighted_kernel_mem_at_infinity hF hG 𝒪 l)
  · have hk : ∀ p, Y.kernel p ∈ 𝒪.O v := fun p => 𝒪.adjoin_mem p v (fun e => wed_100 ⟨p, e.symm⟩) hinf
    exact homogeneous_coordinate_mem _ l n (fun f hf => 𝒪.der_100 _ _ f hf) (hk _) (fun j => hk _)

private lemma left_inverse_mem_local (𝒪 : MarkedSubalgebraFamily Y) (l : ι) (j : 𝓑.sta_100) :
    Y.coordinate_pow_mem_of_homogeneous_system l 0 + derivation_embedding_entry P l j • (Y.exists_bounded_homogeneous_reduction (.inl j))⁻¹ ∈ 𝒪.O (𝒪.pt (.inl j)) := by
  have e : Y.coordinate_pow_mem_of_homogeneous_system l 0 + derivation_embedding_entry P l j • (Y.exists_bounded_homogeneous_reduction (.inl j))⁻¹ = Y.kernel (.inr l) -
      ∑ j' ∈ univ.erase j, derivation_embedding_entry P l j' • Y.kernel (.inl j') -
      derivation_embedding_entry P l j • (Y.kernel (.inl j) - (Y.exists_bounded_homogeneous_reduction (.inl j))⁻¹) := by
    simp only [GermEmbedding.coordinate_pow_mem_of_homogeneous_system, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Function.iterate_zero, id]
    rw [← add_sum_erase _ _ (mem_univ j), smul_sub]
    abel
  rw [e]
  refine sub_mem (sub_mem (kernel_mem_of_ne 𝒪 Sum.inr_ne_inl) (sum_mem fun j' hj' => Subalgebra.smul_mem _ ?_ _))
    (Subalgebra.smul_mem _ (𝒪.kernel_sub_inv_mem _) _)
  exact kernel_mem_of_ne 𝒪 (by simpa using ne_of_mem_erase hj')

private lemma coordinate_power_mem_local (𝒪 : MarkedSubalgebraFamily Y) (l : ι) (n : ℕ) (j : 𝓑.sta_100) :
    Y.exists_bounded_homogeneous_reduction (.inl j) * Y.coordinate_pow_mem_of_homogeneous_system l n ∈ 𝒪.O (𝒪.pt (.inl j)) := by
  refine coordinate_power_induction l n (p := fun g => Y.exists_bounded_homogeneous_reduction (.inl j) * g ∈ 𝒪.O (𝒪.pt (.inl j))) (fun g hg => ?_)
    (fun q g hg => ?_) ?_
  · have e : Y.exists_bounded_homogeneous_reduction (.inl j) * Y.pd (.inr l) g = Y.pd (.inr l) (Y.exists_bounded_homogeneous_reduction (.inl j) * g) := by
      rw [Derivation.leibniz, partial_derivative_coordinate, smul_zero, add_zero, smul_eq_mul]
    rw [e]
    exact 𝒪.der_100 _ _ _ hg
  · rw [mul_smul_comm]
    exact rat_smul_mem_subalgebra_1 _ q hg
  · rw [mul_sub, mul_sum]
    refine sub_mem (kernel_product_mem_local_ring 𝒪 _ _) (sum_mem fun j' _ => ?_)
    rw [mul_smul_comm]
    exact Subalgebra.smul_mem _ (kernel_product_mem_local_ring 𝒪 _ _) _

private lemma local_power_regularity (𝒪 : MarkedSubalgebraFamily Y) (p : 𝓑.sta_100 ⊕ ι) : ∀ (m : ℕ) (F : Y.E), F ∈ 𝒪.O (𝒪.pt p) →
    (F - ∑ k ∈ range m, 𝒪.coeff p k F • Y.exists_bounded_homogeneous_reduction p ^ k) / Y.exists_bounded_homogeneous_reduction p ^ m ∈ 𝒪.O (𝒪.pt p)
  | 0, F, hF => by simpa using hF
  | m + 1, F, hF => by
    have eva_108 := 𝒪.homogeneous_reduction_ne_zero_1 p
    set c := 𝒪.coeff p 0 F
    have hc : algebraMap P.L Y.E c ∈ 𝒪.O (𝒪.pt p) := Subalgebra.algebraMap_mem _ c
    have hFc : F - algebraMap P.L Y.E c ∈ 𝒪.O (𝒪.pt p) := sub_mem hF hc
    have hsub : (⟨_, hFc⟩ : 𝒪.O (𝒪.pt p)) = ⟨F, hF⟩ - algebraMap P.L _ c := Subtype.ext rfl
    have h_loc_18349 : PowerSeries.constantCoeff (𝒪.exists_etale_chart_auxiliary p ⟨_, hFc⟩) = 0 := by
      rw [hsub, map_sub, AlgHom.commutes, PowerSeries.algebraMap_apply, map_sub, PowerSeries.constantCoeff_C]
      simp [c, MarkedSubalgebraFamily.coeff, hF]
    set G := (F - algebraMap P.L Y.E c) / Y.exists_bounded_homogeneous_reduction p
    have hG : G ∈ 𝒪.O (𝒪.pt p) := 𝒪.div_mem p ⟨_, hFc⟩ h_loc_18349
    have hmul : (⟨G, hG⟩ : 𝒪.O (𝒪.pt p)) * ⟨_, 𝒪.coord_mem_local_ring p⟩ = ⟨F, hF⟩ - algebraMap P.L _ c :=
      Subtype.ext (by simp [G, div_mul_cancel₀ _ eva_108])
    have hcoeff : ∀ k, 𝒪.coeff p k G = 𝒪.coeff p (k + 1) F := by
      intro k
      have h := congrArg (fun φ => PowerSeries.coeff (k + 1) φ) (congrArg (𝒪.exists_etale_chart_auxiliary p) hmul)
      simp only [map_mul, 𝒪.prime_series_eq_x, PowerSeries.coeff_succ_mul_X, map_sub, AlgHom.commutes,
        PowerSeries.algebraMap_apply, PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte, sub_zero] at h
      simp only [MarkedSubalgebraFamily.coeff, hG, hF, ↓reduceDIte]
      simpa using h
    have ih := local_power_regularity 𝒪 p m G hG
    simp only [hcoeff] at ih
    have e : (F - ∑ k ∈ range (m + 1), 𝒪.coeff p k F • Y.exists_bounded_homogeneous_reduction p ^ k) / Y.exists_bounded_homogeneous_reduction p ^ (m + 1) =
        (G - ∑ k ∈ range m, 𝒪.coeff p (k + 1) F • Y.exists_bounded_homogeneous_reduction p ^ k) / Y.exists_bounded_homogeneous_reduction p ^ m := by
      have hnum : F - (∑ k ∈ range m, 𝒪.coeff p (k + 1) F • Y.exists_bounded_homogeneous_reduction p ^ (k + 1) + algebraMap P.L Y.E c) =
          Y.exists_bounded_homogeneous_reduction p * (G - ∑ k ∈ range m, 𝒪.coeff p (k + 1) F • Y.exists_bounded_homogeneous_reduction p ^ k) := by
        rw [mul_sub, mul_sum]
        simp only [mul_smul_comm, ← pow_succ', G, mul_div_cancel₀ _ eva_108]
        abel
      rw [sum_range_succ', pow_zero, ← Algebra.algebraMap_eq_smul_one, hnum, pow_succ', mul_div_mul_left _ _ eva_108]
    rw [e]
    exact ih

private lemma right_inverse_power_mem_local (𝒪 : MarkedSubalgebraFamily Y) (i : ι) (m : ℕ) (f : Y.E)
    (hf : Y.exists_bounded_homogeneous_reduction (.inr i) ^ m * f ∈ 𝒪.O (𝒪.pt (.inr i))) :
    f - ∑ n ∈ range m, 𝒪.coeff (.inr i) (m - 1 - n) (Y.exists_bounded_homogeneous_reduction (.inr i) ^ m * f) • (Y.exists_bounded_homogeneous_reduction (.inr i))⁻¹ ^ (n + 1)
      ∈ 𝒪.O (𝒪.pt (.inr i)) := by
  have eva_108 := 𝒪.homogeneous_reduction_ne_zero_1 (.inr i)
  have h := local_power_regularity 𝒪 (.inr i) m _ hf
  set a := fun k => 𝒪.coeff (.inr i) k (Y.exists_bounded_homogeneous_reduction (.inr i) ^ m * f)
  have e : ∑ n ∈ range m, a (m - 1 - n) • (Y.exists_bounded_homogeneous_reduction (.inr i))⁻¹ ^ (n + 1) =
      ∑ k ∈ range m, a k • Y.exists_bounded_homogeneous_reduction (.inr i) ^ k / Y.exists_bounded_homogeneous_reduction (.inr i) ^ m := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k < m := mem_range.mp hk
    have h1 : m - 1 - (m - 1 - k) = k := by omega
    have h2 : m - 1 - k + 1 = m - k := by omega
    rw [h1, h2, smul_div_assoc, inv_pow, pow_sub₀ _ eva_108 hk'.le]
    field_simp
  rw [e, ← sum_div, ← mul_div_cancel_left₀ f (pow_ne_zero m eva_108), ← sub_div]
  simpa [a] using h

private lemma local_membership_of_pole_bounds [CharZero k] (hF : reduced_period_basis_and_differential_laws) (hG : absolute_value_valuation_compatibility_13) (𝒪 : MarkedSubalgebraFamily Y) (I : Finset ι) (m : ℕ)
    (f : Y.E) (wed_100 : ∀ v, v ∉ Set.range 𝒪.pt → f ∈ 𝒪.O v)
    (hq : ∀ j, Y.exists_bounded_homogeneous_reduction (.inl j) * f ∈ 𝒪.O (𝒪.pt (.inl j))) (hout : ∀ i ∉ I, f ∈ 𝒪.O (𝒪.pt (.inr i)))
    (combine_arithmetic_bounds : ∀ i ∈ I, Y.exists_bounded_homogeneous_reduction (.inr i) ^ m * f ∈ 𝒪.O (𝒪.pt (.inr i))) : ∃ c : P.L, f = algebraMap P.L Y.E c +
      ∑ i ∈ I, ∑ n ∈ range m, 𝒪.coeff (.inr i) (m - 1 - n) (Y.exists_bounded_homogeneous_reduction (.inr i) ^ m * f) • Y.coordinate_pow_mem_of_homogeneous_system i n := by
  set a : ι → ℕ → P.L := fun i n => 𝒪.coeff (.inr i) (m - 1 - n) (Y.exists_bounded_homogeneous_reduction (.inr i) ^ m * f)
  set g := f - ∑ i ∈ I, ∑ n ∈ range m, a i n • Y.coordinate_pow_mem_of_homogeneous_system i n with hg
  have h_loc_23654 : ∀ i i' n, i' ≠ i → Y.coordinate_pow_mem_of_homogeneous_system i' n ∈ 𝒪.O (𝒪.pt (.inr i)) := fun i i' n h => by
    have e : Y.indexed_field_coefficient i' n i = Y.coordinate_pow_mem_of_homogeneous_system i' n := by simp [GermEmbedding.indexed_field_coefficient, h]
    exact e ▸ indexed_coefficient_regular 𝒪 i' n i
  have hgx : ∀ i, g ∈ 𝒪.O (𝒪.pt (.inr i)) := by
    intro i
    by_cases hi : i ∈ I
    · have e : g = (f - ∑ n ∈ range m, a i n • (Y.exists_bounded_homogeneous_reduction (.inr i))⁻¹ ^ (n + 1)) -
          ∑ n ∈ range m, a i n • Y.indexed_field_coefficient i n i - ∑ i' ∈ I.erase i, ∑ n ∈ range m, a i' n • Y.coordinate_pow_mem_of_homogeneous_system i' n := by
        rw [hg, ← add_sum_erase _ _ hi]
        simp only [GermEmbedding.indexed_field_coefficient, ↓reduceIte, smul_sub, sum_sub_distrib]
        abel
      rw [e]
      refine sub_mem (sub_mem (right_inverse_power_mem_local 𝒪 i m f (combine_arithmetic_bounds i hi))
        (sum_mem fun n _ => Subalgebra.smul_mem _ (indexed_coefficient_regular 𝒪 i n i) _))
        (sum_mem fun i' hi' => sum_mem fun n _ => Subalgebra.smul_mem _ (h_loc_23654 i i' n (ne_of_mem_erase hi')) _)
    · exact sub_mem (hout i hi) (sum_mem fun i' hi' => sum_mem fun n _ =>
        Subalgebra.smul_mem _ (h_loc_23654 i i' n (fun e => hi (e ▸ hi'))) _)
  have h_loc_6259 : ∀ v, v ∉ Set.range 𝒪.pt → g ∈ 𝒪.O v := fun v h =>
    sub_mem (wed_100 v h) (sum_mem fun i _ => sum_mem fun n _ =>
      Subalgebra.smul_mem _ (coordinate_power_mem_of_unmarked hF hG 𝒪 i n v h) _)
  have hgq : ∀ j, Y.exists_bounded_homogeneous_reduction (.inl j) * g ∈ 𝒪.O (𝒪.pt (.inl j)) := by
    intro j
    rw [hg, mul_sub, mul_sum]
    refine sub_mem (hq j) (sum_mem fun i _ => ?_)
    rw [mul_sum]
    refine sum_mem fun n _ => ?_
    rw [mul_smul_comm]
    exact Subalgebra.smul_mem _ (coordinate_power_mem_local 𝒪 i n j) _
  set r : 𝓑.sta_100 → P.L := fun j => 𝒪.coeff (.inl j) 0 (Y.exists_bounded_homogeneous_reduction (.inl j) * g)
  set h := g - ∑ j, r j • Y.kernel (.inl j) with hh
  have hfin : ∀ l, l ≠ 𝒪.inf → h ∈ 𝒪.O l := by
    intro l hl
    by_cases hr : l ∈ Set.range 𝒪.pt
    · obtain ⟨p, rfl⟩ := hr
      cases p with
      | inr i => exact sub_mem (hgx i) (sum_mem fun j _ => Subalgebra.smul_mem _ (kernel_mem_of_ne 𝒪 Sum.inl_ne_inr) _)
      | inl j =>
        have h1 := local_power_regularity 𝒪 (.inl j) 1 _ (hgq j)
        have e : h = (Y.exists_bounded_homogeneous_reduction (.inl j) * g - ∑ k ∈ range 1, 𝒪.coeff (.inl j) k (Y.exists_bounded_homogeneous_reduction (.inl j) * g) •
            Y.exists_bounded_homogeneous_reduction (.inl j) ^ k) / Y.exists_bounded_homogeneous_reduction (.inl j) ^ 1 - r j • (Y.kernel (.inl j) - (Y.exists_bounded_homogeneous_reduction (.inl j))⁻¹) -
            ∑ j' ∈ univ.erase j, r j' • Y.kernel (.inl j') := by
          have eva_108 := 𝒪.homogeneous_reduction_ne_zero_1 (.inl j)
          rw [hh, ← add_sum_erase _ _ (mem_univ j)]
          simp only [sum_range_one, pow_zero, pow_one, sub_div, mul_div_cancel_left₀ _ eva_108, smul_sub, r]
          rw [smul_div_assoc, one_div]
          abel
        rw [e]
        refine sub_mem (sub_mem h1 (Subalgebra.smul_mem _ (𝒪.kernel_sub_inv_mem _) _)) (sum_mem fun j' hj' => ?_)
        exact Subalgebra.smul_mem _ (kernel_mem_of_ne 𝒪 (by simpa using ne_of_mem_erase hj')) _
    · exact sub_mem (h_loc_6259 l hr) (sum_mem fun j _ =>
        Subalgebra.smul_mem _ (𝒪.adjoin_mem _ l (fun e => hr ⟨_, e.symm⟩) hl) _)
  have hinf : 𝒪.inf ∉ Set.range 𝒪.pt := fun ⟨p, hp⟩ => 𝒪.coordinate_map_ne_zero p hp
  have hlc : Finsupp.linearCombination P.L Y.kernel (∑ j, Finsupp.single (.inl j) (r j)) =
      ∑ j, r j • Y.kernel (.inl j) := by
    simp only [map_sum, Finsupp.linearCombination_single]
  obtain ⟨c, hc⟩ := 𝒪.inf_split (∑ j, Finsupp.single (.inl j) (r j)) h hfin
    (by rw [sum_smul_eq_linear_combination, hlc, hh, add_sub_cancel]; exact h_loc_6259 _ hinf)
  have weierstrass_root_parameters := (𝒪.sum_mem_iff_reduction_eq_zero (∑ j, Finsupp.single (.inl j) (r j))).1 (by
    rw [sum_smul_eq_linear_combination, hlc]
    have e : ∑ j, r j • Y.kernel (.inl j) = g - algebraMap P.L Y.E c := by rw [hc, hh]; abel
    rw [e]
    exact sub_mem (h_loc_6259 _ hinf) (Subalgebra.algebraMap_mem _ c))
  rw [sum_smul_eq_linear_combination] at weierstrass_root_parameters
  simp only [map_sum, Finsupp.linearCombination_single] at weierstrass_root_parameters
  have hr0 : r = 0 := by
    have hM : Matrix.vecMul r (Matrix.of fun j b => exi_110 P (.inl j) b) = 0 := by
      funext b
      have := congrFun weierstrass_root_parameters b
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using this
    have h2 := congrArg (fun w => Matrix.vecMul w (Matrix.of fun j b => exi_110 P (.inl j) b)⁻¹) hM
    simp only [Matrix.vecMul_vecMul, Matrix.zero_vecMul] at h2
    rwa [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (embedded_basis_matrix hF hG)), Matrix.vecMul_one] at h2
  refine ⟨c, ?_⟩
  have mem_bot_of_is_algebraic : g = algebraMap P.L Y.E c := by
    rw [hc, hh, hr0]
    simp
  rw [← mem_bot_of_is_algebraic, hg]
  abel

theorem intermediate_field_mv_polynomial_bound : mv_polynomial_extension_condition := by
  intro hF hG k K _ _ _ _ 𝓑 ι _ P Y 𝒪
  exact ⟨fun l n i => indexed_coefficient_regular 𝒪 l n i, fun l n v wed_100 => coordinate_power_mem_of_unmarked hF hG 𝒪 l n v wed_100,
    fun l j => left_inverse_mem_local 𝒪 l j, local_membership_of_pole_bounds hF hG 𝒪⟩

end Corollaries_1.Curves_1
