import P.FinitePrimeHeight_M41134
import P.PrimeRingCriterion_M76977
import P.WeightSingle_M81211
import Q.ArithmeticAction_M31110
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section Filtration
variable {σ S : Type} [CommRing S]

private def ring_filtration_of_submodules (Φ : MultivariatePolynomial_2.Mri_100 S) : MultivariatePolynomial_2.Mri_100 (MvPolynomial σ S) where
  F x :=
    { carrier := {f | ∀ β, f.coeff β ∈ Φ.F x}
      zero_mem' := fun β => by rw [MvPolynomial.coeff_zero]; exact zero_mem _
      add_mem' := fun hf hg β => by rw [MvPolynomial.coeff_add]; exact add_mem (hf β) (hg β)
      neg_mem' := fun hf β => by rw [coeff_neg]; exact neg_mem (hf β) }
  one := fun β => by
    classical
    rw [coeff_one]
    split_ifs
    exacts [Φ.one, zero_mem _]
  mul := fun hf hg β => by
    classical
    rw [coeff_mul]
    exact sum_mem fun x _ => Φ.mul (hf _) (hg _)

private theorem weighted_filtration_monotone_1 {Φ : MultivariatePolynomial_2.Mri_100 S} (hm : Monotone Φ.F) : Monotone (ring_filtration_of_submodules (σ := σ)
    Φ).F :=
  fun _ _ h _ hf β => hm h (hf β)

private theorem witt_coefficient_condition_map_const {p : ℕ} [Fact p.Prime] {Φ : MultivariatePolynomial_2.Mri_100 S} {γ : ℤ} {m : ℕ} {a : WittVector p
    S}
    (ha : MultivariatePolynomial_2.witt_coefficient_condition Φ γ m a) : MultivariatePolynomial_2.witt_coefficient_condition (ring_filtration_of_submodules (σ := σ) Φ) γ m (WittVector.map (C : S →+*
        MvPolynomial σ S) a) :=
  fun j hj β => by
    classical
    rw [WittVector.map_coeff, coeff_C]
    split_ifs
    exacts [ha j hj, zero_mem _]
end Filtration

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

omit [Fact (Nat.Prime p)] in
private theorem weight_map_binary_indices {N m : ℕ} (j₁ j₂ : Fin N) (I : Mat_100 fun _ : Fin 2 => m +
    1) :
    finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.mapDomain (extend_binary_relation_term m j₁ j₂) I) = finrank_adjoin_le_card_of_galois_labels p 1 I := by
  unfold finrank_adjoin_le_card_of_galois_labels
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by
      simp [add_smul])]
  rfl

private theorem constant_depth_weight_filtration_mono {ι : Type} {dep : ι → ℕ} {γ γ' : ℝ} (h : γ ≤
    γ') : weight_filtration_1 p dep K 1 γ ≤ weight_filtration_1 p dep K 1 γ' :=
  fun _ hQ => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

private theorem weight_filtration_mul_le_add_index {ι : Type} {dep : ι → ℕ} (γ γ' : ℝ) :
    weight_filtration_1 p dep K 1 γ * weight_filtration_1 p dep K 1 γ' ≤ weight_filtration_1 p dep K 1 (γ + γ') :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_weight_filtration_add_2 ha hb

private theorem homogeneous_aeval_linear {σ τ : Type} {h : MvPolynomial σ K} {δ : ℕ} (hh :
    h.IsHomogeneous δ)
    (g : σ → MvPolynomial τ K) (hg : ∀ i, (g i).IsHomogeneous 1) : (aeval g h).IsHomogeneous δ := by
  rw [h.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial, Finsupp.prod]
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ d.support, 1 * d i = δ := by
    have := hh (mem_support_iff.1 hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum]
    simp
  have h1 := (isHomogeneous_C (σ := τ) (h.coeff d)).mul
    (IsHomogeneous.prod d.support (fun i => g i ^ d i) (fun i => 1 * d i) fun i _ => (hg i).pow (d
        i))
  rw [zero_add, exists_weighted_homogeneous_monic_relation] at h1
  simpa [algebraMap_eq] using h1
end Lemmas


section h_arg_14596
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

omit [Fact (Nat.Prime p)] in
private theorem eval_witt_eq_aeval_frobenius {ι S : Type} [CommRing S] [Algebra K S] {m : ℕ} (u : WittCoordinateLift p ι S) (h :
    MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) u (disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K h) = aeval (fun l => (u l).coeff 0 ^
        p ^ m) h := by
  rw [disjoint_average_norm_dist_bounds, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f h) (funext fun l => ?_)
  have e : (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l).coeff 0 = X (⟨(l, 0), Nat.succ_pos m⟩ : RelationTerm fun _ : ι
      => m + 1) := by
    simp [exists_universal_support_polynomial]
    rfl
  rw [map_pow, e, Nat.add_sub_cancel]
  exact congrArg (· ^ p ^ m) (ev_variable (K := K) u _)

private theorem witt_mul_coeff_congr {R : Type} [CommRing R] {n : ℕ} {a b : WittVector p R} (c
    : WittVector p R)
    (h : ∀ j < n, a.coeff j = b.coeff j) {k : ℕ} (hk : k < n) : (a * c).coeff k = (b *
        c).coeff k := by
  have ht : WittVector.truncate n a = WittVector.truncate n b := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2
  have h2 : WittVector.truncate n (a * c) = WittVector.truncate n (b * c) := by
      rw [map_mul, map_mul, ht]
  have h3 := congrArg (fun x => TruncatedWittVector.coeff (⟨k, hk⟩ : Fin n) x) h2
  simpa only [WittVector.coeff_truncate] using h3
end h_arg_14596

def polynomial_system_condition_5 : Prop :=
  ∀ (m N₁ p : ℕ) [Fact p.Prime], (N₁ + 2 * m + 4) ^ (4 * m + 2) < p → ∀ (K : Type) [Field K]
    [CharP K p] (Q : Pol_101 K fun _ : Fin 2 => m + 1) (γ : ℝ), Q ≠ 0 → Q ∈ weighted_polynomial_subspace p _ K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
        δ ≤ (N₁ + 2 * m + 4) ^ (4 * m + 2) ∧ disjoint_average_norm_dist_bounds p _ K h ∈ polynomial_threshold_ideal p (4 * m + 3) Q

theorem prime_family_bound_of_estimates (h_loc_1938 : polynomial_system_condition_5) (hC : polynomial_weight_condition_2) (hR : polynomial_support_condition_15) (hE :
    polynomial_substitution_condition_39) (hI :
    polynomial_degree_condition_105) : indexed_polynomial_condition_1 := by
  intro p _ K _ _ _ ι _ _ N m LieDirectSumDecomposition y hN hy hp P₀ γ hP0 h_loc_2914 hγ coordinate_linear_map_2 hNN j₁ j₂ hj
  have h_loc_15185 : Monotone (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1)
      Finset.univ).F := MultivariatePolynomials_1.polynomial_filtration_monotone_2
  obtain ⟨huni, h_arg_868, h_loc_16210, height_bihomogeneous_le⟩ := hR p K ι N m y hN hy
  choose! c h_mem_2316 h_arg_13193 hc0 using fun j (h : j ≠ j₁) => height_bihomogeneous_le j₁ j h
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  set ξ := witt_column p K m y j₁ with hξ
  set t := ξ.coeff 0 with ht
  set h_loc_8761 := witt_vector_transform p (m + 1) ξ with h_loc_24765
  let s : Fin N → WittVector p (MvPolynomial (RelationTerm fun _ : Fin N => m + 1) (Pol_101 K fun _ : ι => m +
      1)) :=
    exists_universal_support_polynomial p (fun _ : Fin N => m + 1) (Pol_101 K fun _ : ι => m + 1)
  let h_loc_4466 := Finset.univ.filter fun j : Fin N => j ≠ j₁ ∧ j ≠ j₂
  let polynomial_scale_index : WittVector p (Pol_101 K fun _ : ι => m + 1) →+*
      WittVector p (MvPolynomial (RelationTerm fun _ : Fin N => m + 1) (Pol_101 K fun _ : ι => m +
          1)) := WittVector.map C
  let a : Fin (N - 1) → WittVector p (MvPolynomial (RelationTerm fun _ : Fin N => m + 1) (Pol_101 K fun _ : ι =>
      m + 1)) :=
    fun b => polynomial_scale_index (c j₂ b) + ∑ j ∈ h_loc_4466, polynomial_scale_index h_loc_8761 * s j * polynomial_scale_index (c j b)
  let z := witt_coordinate_lift_of_rows p K (RelationTerm fun _ : Fin N => m + 1) m N y a
  have hz : ∀ i, z i = polynomial_scale_index (∑ b, c j₂ b * exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y b i)) +
      ∑ j ∈ h_loc_4466, polynomial_scale_index h_loc_8761 * s j * polynomial_scale_index (∑ b, c j b * exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y b i)) := by
    intro i
    simp only [z, witt_coordinate_lift_of_rows, a, polynomial_scale_index, map_sum, map_mul, add_mul, Finset.sum_add_distrib,
        Finset.sum_mul,
      Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
  have h_ne_52 : ∀ j ∈ h_loc_4466, j ≠ j₁ ∧ j ≠ j₂ := fun j hj => (Finset.mem_filter.1 hj).2
  have h_loc_24142 : z j₂ = polynomial_scale_index ξ := by
    rw [hz, h_arg_13193 j₂ hj.symm j₂ hj.symm, if_pos rfl, Finset.sum_eq_zero fun j h_mem_1935 => ?_, add_zero]
    rw [h_arg_13193 j (h_ne_52 j h_mem_1935).1 j₂ hj.symm, if_neg (Ne.symm (h_ne_52 j h_mem_1935).2), map_zero, mul_zero]
  have h_ne_208 : ∀ i, i ≠ j₁ → i ≠ j₂ → z i = polynomial_scale_index (ξ * h_loc_8761) * s i := by
    intro i hi1 norm_inv_two_mul_i_le_one
    rw [hz, h_arg_13193 j₂ hj.symm i hi1, if_neg norm_inv_two_mul_i_le_one, map_zero, zero_add, Finset.sum_eq_single i]
    · rw [h_arg_13193 i hi1 i hi1, if_pos rfl, map_mul]
      ring
    · intro j h_mem_1935 hji
      rw [h_arg_13193 j (h_ne_52 j h_mem_1935).1 i hi1, if_neg (Ne.symm hji), map_zero, mul_zero]
    · intro h_arg_2536
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi1, norm_inv_two_mul_i_le_one⟩) h_arg_2536
  have hs : ∀ v : RelationTerm (fun _ : Fin N => m + 1), (s v.1.1).coeff v.1.2 = X v := by
    intro v
    simp only [s, exists_universal_support_polynomial, WittVector.coeff_mk, dif_pos v.2] <;> rfl
  have bounded_integral_weighted_coeff : ∀ v : RelationTerm (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v := by
    intro v h1 h2
    rw [h_ne_208 _ h1 h2]
    simp only [polynomial_scale_index]
    rw [witt_mul_coeff_congr (b := WittVector.map C (WittVector.teichmuller p t ^ (m + 1))) _
        (fun j hj => ?_) v.2]
    · rw [map_pow, WittVector.map_teichmuller, ← map_pow (WittVector.teichmuller p),
        MultivariatePolynomial_2.teichmuller_mul_coeff_2, hs,
        ← map_pow, ← map_pow, ← pow_mul]
    · rw [WittVector.map_coeff, WittVector.map_coeff]
      exact congrArg C (prime_ring_criterion_1 p _ (m + 1) ξ j hj)
  have h_lt_825 : ∀ x, WittVector.map constantCoeff (polynomial_scale_index x) = x := by
    intro x
    ext n
    simp [polynomial_scale_index, WittVector.map_coeff]
  have hs0 : ∀ j, WittVector.map constantCoeff (s j) = 0 := by
    intro j
    refine WittVector.ext fun n => ?_
    simp only [s, exists_universal_support_polynomial, WittVector.map_coeff, WittVector.coeff_mk, WittVector.zero_coeff]
    split_ifs
    · exact constantCoeff_X (R := Pol_101 K fun _ : ι => m + 1) _
    · exact map_zero _
  have h_loc_17572 : WittVector.map constantCoeff (z j₁) = ∑ b, c j₂ b * exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y
      b j₁) := by
    rw [hz, map_add, h_lt_825, map_sum]
    simp only [map_mul, h_lt_825, hs0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have h_loc_7422 := h_arg_868 j₁
  have exc_101 : t ∈ (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F ((N - 1 : ℕ) : ℤ) := by
    simpa using h_loc_7422 0 (Nat.zero_le _)
  have h_loc_21691 : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((m : ℤ) * ((N - 1 :
      ℕ) : ℤ)) m h_loc_8761 := by
    rw [h_loc_24765, witt_vector_transform]
    refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun i hi => ?_
    have hi' : i < m + 1 := Finset.mem_range.1 hi
    have h1 := (MultivariatePolynomial_2.witt_coefficient_condition.witt_weight_bound_teichmuller (p := p) (m := m) exc_101).pow (m + 1 - 1 - i)
    have hsub : MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
        (ξ - WittVector.teichmuller p t) := by
      rw [sub_eq_add_neg]
      exact h_loc_7422.add (MultivariatePolynomial_2.witt_coefficient_condition.witt_weight_bound_teichmuller exc_101).exi_106
    have h2 := hsub.exi_106.pow i
    have e : (m + 1 - 1 - i : ℕ) + i = m := by omega
    exact (h1.mul h2).ideal_morphism_transport (by rw [← add_mul, ← Nat.cast_add, e])
  have h_mem_2399 : ∀ j, MultivariatePolynomial_2.witt_coefficient_condition (ring_filtration_of_submodules (σ := RelationTerm fun _ : Fin N => m + 1)
      (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ)) 0 m (s j) := by
    have hX1 : ∀ (v : RelationTerm fun _ : Fin N => m + 1) (β : Mat_100 fun _ : Fin N => m + 1),
        (X v : MvPolynomial (RelationTerm fun _ : Fin N => m + 1) (Pol_101 K fun _ : ι => m + 1)).coeff β ∈
          (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F 0 := by
      classical
      intro v β
      rw [coeff_X']
      split_ifs
      · exact (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).one
      · exact zero_mem _
    intro j k _
    show ∀ β, _
    intro β
    simp only [s, exists_universal_support_polynomial, WittVector.coeff_mk]
    split_ifs with hk
    · simpa using hX1 ⟨(j, k), hk⟩ β
    · simp
  have haI : ∀ b, MultivariatePolynomial_2.witt_coefficient_condition (ring_filtration_of_submodules (σ := RelationTerm fun _ : Fin N => m + 1)
      (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ)) (((m + 1) * (N - 1) : ℕ) : ℤ) m (a
          b) := by
    intro b
    have hm' := weighted_filtration_monotone_1 (σ := RelationTerm fun _ : Fin N => m + 1) h_loc_15185
    refine MultivariatePolynomial_2.witt_coefficient_condition.add ?_ (MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun j h_mem_1935 => ?_)
    · have h0 : (0 : ℤ) ≤ ((N - 1 : ℕ) : ℤ) := by positivity
      have h1 : (0 : ℤ) ≤ (m : ℤ) := by positivity
      exact (witt_coefficient_condition_map_const (h_mem_2316 j₂ hj.symm b)).mono hm' (by push_cast; nlinarith)
    · exact (((witt_coefficient_condition_map_const h_loc_21691).mul (h_mem_2399 j)).mul (witt_coefficient_condition_map_const (h_mem_2316 j (h_ne_52 j h_mem_1935).1 b))).ideal_morphism_transport (by
        push_cast; ring)
  obtain ⟨h_le_8212, hex⟩ := hI p K N m j₁ j₂ hj P₀
  obtain ⟨b₀, h_arg_7702, h_arg_6050, hPb⟩ := hex hP0
  set w := finite_prime_height_1 m j₁ j₂ p b₀ with hw
  set Int_100 := binary_polynomial_atlas m j₁ j₂ K b₀ P₀ with h_arg_12154
  let u : Fin 2 → WittVector p (Pol_101 K fun _ : ι => m + 1) := ![∑ b, c j₂ b * exists_universal_support_polynomial p (fun _ : ι => m +
      1) K (y b j₁), ξ]
  have hK1 : ∀ I₂ : Mat_100 fun _ : Fin 2 => m + 1, finrank_adjoin_le_card_of_galois_labels p 1 I₂ ≤ 4 * m + 3 →
      t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (D p K I₂ Int_100) ∈
        coordinate_linear_map_2 * weight_filtration_1 p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ) := by
    intro I₂ hI₂
    have key := hE p K (Pol_101 K fun _ : ι => m + 1) N m j₁ j₂ hj P₀ b₀ h_arg_7702 h_arg_6050 u t z (by
        simpa [u] using h_loc_17572)
      (by simpa [u, polynomial_scale_index] using h_loc_24142) bounded_integral_weighted_coeff I₂
    rw [← hw, ← h_arg_12154] at key
    rw [← key]
    refine hC p K ι N m y _ γ coordinate_linear_map_2 ?_ ?_ (RelationTerm fun _ : Fin N => m + 1) ((m + 1) * (N - 1)) a
      (fun b j hj β => haI b j hj β) b₀
    · have h1 := derivative_mem_weighted_subspace (ω := 1) (Finsupp.mapDomain (extend_binary_relation_term m j₁ j₂) I₂) h_loc_2914
      refine mem_iff_support_weight_le.2 fun a' ha' => ?_
      rw [mem_weighted_polynomial_subspace_iff.1 h1 a' ha']
      have := degree_nonneg_of_effective (p := p) (ω := (1 : Fin N → ℝ)) (fun _ => zero_le_one) (Finsupp.mapDomain
          (extend_binary_relation_term m j₁ j₂) I₂)
      linarith
    · intro a'
      exact hNN a' _ (by rw [weight_map_binary_indices]; exact hI₂)
  have hγ' := h_le_8212 b₀ γ h_arg_7702 h_loc_2914
  rw [← hw, ← h_arg_12154] at hγ'
  have h_loc_18163 : (0 : ℝ) < p := by exact_mod_cast hp0
  have hpne : (p : ℝ) ≠ 0 := h_loc_18163.ne'
  have h_le_8437 : 0 ≤ γ - (w : ℝ) * p / (p : ℝ) ^ (m + 1) := by
    obtain ⟨a', ha'⟩ := MvPolynomial.support_nonempty.2 hPb
    rw [← mem_weighted_polynomial_subspace_iff.1 hγ' a' ha']
    exact degree_nonneg_of_effective (fun _ => zero_le_one) a'
  have hw0 : (0 : ℝ) ≤ (w : ℝ) * p / (p : ℝ) ^ (m + 1) := by positivity
  obtain ⟨h₀, δ₀, hh₀, h_arg_2713, hδ₀, h_arg_3103⟩ :=
    h_loc_1938 m LieDirectSumDecomposition p ((Nat.le_add_right _ _).trans_lt hp) K Int_100 _ hPb hγ' (by linarith)
  have hgr := exists_filtered_derivative_representation hγ' (homogeneous_transform_mem (fun _ => Nat.le_add_left 1 m) h_arg_2713) h_arg_3103
  have hu : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N : ℕ) : ℤ) m (u
      l) := by
    intro l
    fin_cases l
    · show MultivariatePolynomial_2.witt_coefficient_condition _ ((N : ℕ) : ℤ) m (∑ b, c j₂ b * exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y b j₁))
      exact MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun b _ => ((h_mem_2316 j₂ hj.symm b).mul (huni _)).ideal_morphism_transport
        (show ((N - 1 : ℕ) : ℤ) + 1 = ((N : ℕ) : ℤ) by omega)
    · show MultivariatePolynomial_2.witt_coefficient_condition _ ((N : ℕ) : ℤ) m ξ
      exact h_loc_7422.mono h_loc_15185 (show ((N - 1 : ℕ) : ℤ) ≤ ((N : ℕ) : ℤ) by omega)
  have h_loc_3471 : t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (disjoint_average_norm_dist_bounds p (fun _ : Fin 2 => m + 1)
      K h₀) ∈
      coordinate_linear_map_2 * weight_filtration_1 p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀) := by
    have hsub : Submodule.span K {x | ∃ I : Mat_100 fun _ : Fin 2 => m + 1, finrank_adjoin_le_card_of_galois_labels p 1 I ≤ 4 * m + 3 ∧
        ∃ A ∈ weight_filtration_1 p (fun _ : Fin 2 => m + 1) K 1 δ₀, x = D p K I Int_100 * A} ≤
        Submodule.comap ((LinearMap.mulLeft K (t ^ ((m + 1) * w))).comp (ev K (fun _ : Fin 2 => m
            + 1) u).toLinearMap)
          (coordinate_linear_map_2 * weight_filtration_1 p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I₂, hI₂, A, hA, rfl⟩
      show t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (D p K I₂ Int_100 * A) ∈
        coordinate_linear_map_2 * weight_filtration_1 p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀)
      rw [map_mul, ← mul_assoc]
      have h1 := hK1 I₂ hI₂
      have h2 : ev K (fun _ : Fin 2 => m + 1) u A ∈ weight_filtration_1 p (fun _ : ι => m + 1) K 1 ((N : ℕ) * (δ₀
          : ℝ)) :=
        MultivariatePolynomials_1.witt_coefficient_weight_bound (fun _ => le_rfl) hu hA
      have h3 := Submodule.mul_mem_mul h1 h2
      rw [mul_assoc] at h3
      exact (Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul ha (weight_filtration_mul_le_add_index _ _ hb)) h3
    exact hsub hgr
  have exi_115 : ev K (fun _ : Fin 2 => m + 1) u (disjoint_average_norm_dist_bounds p (fun _ : Fin 2 => m + 1) K h₀) =
      aeval ![-disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (column_minor_polynomial K y j₂), disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (column_minor_polynomial K y
          j₁)] h₀ := by
    rw [eval_witt_eq_aeval_frobenius]
    refine congrArg (fun f => aeval f h₀) (funext fun l => ?_)
    fin_cases l
    · show (∑ b, c j₂ b * exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 ^ p ^ m =
        -disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (column_minor_polynomial K y j₂)
      rw [hc0 j₂ hj.symm, h_loc_16210 j₂, neg_pow, neg_one_pow_char_pow, neg_one_mul]
    · show ξ.coeff 0 ^ p ^ m = disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (column_minor_polynomial K y j₁)
      rw [h_loc_16210 j₁]
  have hP : 0 < p ^ m := pow_pos hp0 m
  have hdm := Nat.div_add_mod ((m + 1) * w + p ^ m - 1) (p ^ m)
  have orbit_height := Nat.mod_lt ((m + 1) * w + p ^ m - 1) hP
  set E := ((m + 1) * w + p ^ m - 1) / p ^ m with h_le_3797
  have h_mem_1693 : w ≤ LieDirectSumDecomposition * p ^ m := by
    have projection_intertwines_matrix : (0 : ℝ) < (p : ℝ) ^ m := pow_pos h_loc_18163 m
    have e : (w : ℝ) * p / (p : ℝ) ^ (m + 1) = w / (p : ℝ) ^ m := by
      rw [pow_succ]
      field_simp
    have h1 : (w : ℝ) / (p : ℝ) ^ m ≤ LieDirectSumDecomposition := by linarith
    rw [div_le_iff₀ projection_intertwines_matrix] at h1
    exact_mod_cast h1
  have h_le_7001 : (m + 1) * w ≤ (m + 1) * (LieDirectSumDecomposition * p ^ m) := Nat.mul_le_mul_left _ h_mem_1693
  have number_field_polynomial_4 : (m + 1) * w ≤ p ^ m * E ∧ p ^ m * E - (m + 1) * w < p ^ m ∧ E ≤ (m + 1) * LieDirectSumDecomposition := by
    have e : p ^ m * ((m + 1) * LieDirectSumDecomposition + 1) = (m + 1) * (LieDirectSumDecomposition * p ^ m) + p ^ m := by ring
    have h3 : p ^ m * E < p ^ m * ((m + 1) * LieDirectSumDecomposition + 1) := by
      rw [e]
      generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm orbit_height
      generalize p ^ m * E = scale_growth_condition at hdm ⊢
      generalize (m + 1) * (LieDirectSumDecomposition * p ^ m) = Y at h_le_7001 ⊢
      generalize (m + 1) * w = X at hdm h_le_7001
      generalize p ^ m = P at hdm orbit_height hP ⊢
      omega
    refine ⟨?_, ?_, Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h3)⟩
    · generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm orbit_height
      generalize p ^ m * E = scale_growth_condition at hdm ⊢
      generalize (m + 1) * w = X at hdm ⊢
      generalize p ^ m = P at hdm orbit_height hP ⊢
      omega
    · generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm orbit_height
      generalize p ^ m * E = scale_growth_condition at hdm ⊢
      generalize (m + 1) * w = X at hdm ⊢
      generalize p ^ m = P at hdm orbit_height hP ⊢
      omega
  obtain ⟨number_field_polynomial_4, double_block_equiv_1, specialize_rename_eq_aeval⟩ := number_field_polynomial_4
  refine ⟨X 0 ^ E * aeval ![-X 1, X 0] h₀, E + δ₀, ?_, ?_, ?_, ?_⟩
  · have hinv : aeval ![(X 1 : MvPolynomial (Fin 2) K), -X 0] (aeval ![(-X 1 : MvPolynomial (Fin
      2) K), X 0] h₀) = h₀ := by
      rw [← AlgHom.comp_apply, comp_aeval]
      have e : (fun i : Fin 2 => aeval ![(X 1 : MvPolynomial (Fin 2) K), -X 0]
          (![(-X 1 : MvPolynomial (Fin 2) K), X 0] i)) = (X : Fin 2 → MvPolynomial (Fin 2) K) := by
        funext i
        fin_cases i <;> simp
      rw [e, aeval_X_left_apply]
    refine mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) fun h0 => hh₀ ?_
    rw [← hinv, h0, map_zero]
  · refine (isHomogeneous_X_pow (0 : Fin 2) E).mul (homogeneous_aeval_linear h_arg_2713 _ fun i =>
      ?_)
    fin_cases i
    · simpa using (isHomogeneous_X K (1 : Fin 2)).neg
    · simpa using isHomogeneous_X K (0 : Fin 2)
  · unfold polynomial_dimension_bound_2
    generalize (LieDirectSumDecomposition + 2 * m + 4) ^ (4 * m + 2) = B at hδ₀ ⊢
    generalize (m + 1) * LieDirectSumDecomposition = integral_matrix_polynomial_bound at specialize_rename_eq_aeval ⊢
    omega
  · have spe_100 : ∀ H : MvPolynomial (Fin 2) K, disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (aeval ![column_minor_polynomial K y j₁, column_minor_polynomial
      K y j₂] H) =
        aeval ![disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (column_minor_polynomial K y j₁), disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (column_minor_polynomial K y
            j₂)] H := by
      intro H
      rw [← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun f => aeval f H) (funext fun i => ?_)
      fin_cases i <;> simp
    have finite_prime_condition_of_max_valuation_diff : aeval ![disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (column_minor_polynomial K y j₁), disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (column_minor_polynomial
        K y j₂)]
        (aeval ![(-X 1 : MvPolynomial (Fin 2) K), X 0] h₀) =
        aeval ![-disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (column_minor_polynomial K y j₂), disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (column_minor_polynomial K y
            j₁)] h₀ := by
      rw [← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun f => aeval f h₀) (funext fun i => ?_)
      fin_cases i <;> simp
    rw [spe_100, map_mul, map_pow, aeval_X, finite_prime_condition_of_max_valuation_diff, ← exi_115]
    simp only [Matrix.cons_val_zero]
    rw [h_loc_16210 j₁, ← hξ, ← ht, ← pow_mul, ← Nat.sub_add_cancel number_field_polynomial_4, pow_add, mul_assoc]
    set r := p ^ m * E - (m + 1) * w with hr
    have trace_bound_of_entry_bounds : t ^ r ∈ weight_filtration_1 p (fun _ : ι => m + 1) K 1 ((r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ)
        ^ (m + 1))) := by
      have h1 := MultivariatePolynomials_1.mem_weight_filtration_2 (fun _ => le_rfl) exc_101
      rw [MultivariatePolynomials_1.univ_coefficient_eq_one, Int.cast_natCast] at h1
      exact pow_mem_weight_filtration_4 h1 _
    have exists_weighted_homogeneous_monic_relation : (((m + 1) * (N - 1) : ℕ) : ℝ) * γ + (N : ℝ) * δ₀ +
        (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) ≤ (decomposition_bound N m LieDirectSumDecomposition : ℝ) := by
      have projection_intertwines_matrix : (0 : ℝ) < (p : ℝ) ^ m := pow_pos h_loc_18163 m
      have h_loc_5812 : (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) ≤ ((N - 1 : ℕ) : ℝ) := by
        have e : (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) = ((N - 1 : ℕ) : ℝ) * (r /
            (p : ℝ) ^ m) := by
          rw [pow_succ]
          field_simp
        have h5 : (r : ℝ) / (p : ℝ) ^ m ≤ 1 := by
          rw [div_le_one projection_intertwines_matrix]
          exact_mod_cast double_block_equiv_1.le
        rw [e]
        exact mul_le_of_le_one_right (by positivity) h5
      have h_loc_9999 : (m + 1) * (N - 1) * LieDirectSumDecomposition + N * polynomial_dimension_bound_2 m LieDirectSumDecomposition + (N -
          1) ≤ decomposition_bound N m LieDirectSumDecomposition := by
        unfold decomposition_bound
        have h3 : N ≤ 4 * N * (m + 1) :=
          (Nat.le_mul_of_pos_left N (by norm_num)).trans (Nat.le_mul_of_pos_right _ m.succ_pos)
        have h2 : (m + 1) * (N - 1) ≤ 4 * N * (m + 1) := by
          rw [mul_comm]
          exact Nat.mul_le_mul_right _
            ((Nat.sub_le N 1).trans (Nat.le_mul_of_pos_left N (by norm_num)))
        have abv_100 : (m + 1) * (N - 1) * LieDirectSumDecomposition ≤ 4 * N * (m + 1) * LieDirectSumDecomposition := Nat.mul_le_mul_right _ h2
        have h7 : N * polynomial_dimension_bound_2 m LieDirectSumDecomposition ≤ 4 * N * (m +
            1) * polynomial_dimension_bound_2 m LieDirectSumDecomposition := Nat.mul_le_mul_right _ h3
        have h_loc_9582 : N - 1 ≤ 4 * N * (m + 1) := (Nat.sub_le N 1).trans h3
        have e : 4 * N * (m + 1) * (polynomial_dimension_bound_2 m LieDirectSumDecomposition + LieDirectSumDecomposition + 1) =
            4 * N * (m + 1) * polynomial_dimension_bound_2 m LieDirectSumDecomposition + 4 * N * (m + 1) * LieDirectSumDecomposition + 4 * N * (m +
                1) := by ring
        rw [e]
        linarith
      have h_loc_5478 : ((((m + 1) * (N - 1) * LieDirectSumDecomposition + N * polynomial_dimension_bound_2 m LieDirectSumDecomposition + (N - 1) : ℕ)) :
          ℝ) ≤ decomposition_bound N m LieDirectSumDecomposition := by
        exact_mod_cast h_loc_9999
      have h_le_3772 : (δ₀ : ℝ) ≤ polynomial_dimension_bound_2 m LieDirectSumDecomposition := by
        have : δ₀ ≤ polynomial_dimension_bound_2 m LieDirectSumDecomposition := hδ₀.trans (Nat.le_add_right _ _)
        exact_mod_cast this
      have h_lt_820 : (((m + 1) * (N - 1) : ℕ) : ℝ) * γ ≤ (((m + 1) * (N - 1) : ℕ) : ℝ) * LieDirectSumDecomposition :=
        mul_le_mul_of_nonneg_left hγ (by positivity)
      have h_le_1458 : (N : ℝ) * δ₀ ≤ N * polynomial_dimension_bound_2 m LieDirectSumDecomposition := mul_le_mul_of_nonneg_left h_le_3772 (by
          positivity)
      push_cast at h_loc_5478 h_lt_820 ⊢
      linarith
    have hle : coordinate_linear_map_2 * (weight_filtration_1 p (fun _ : ι => m + 1) K 1 ((((m + 1) * (N - 1) : ℕ) : ℝ) * γ + (N : ℝ) *
        δ₀) *
        weight_filtration_1 p (fun _ : ι => m + 1) K 1 ((r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)))) ≤
        coordinate_linear_map_2 * weight_filtration_1 p (fun _ : ι => m + 1) K 1 (decomposition_bound N m LieDirectSumDecomposition : ℝ) :=
      Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul ha (((weight_filtration_mul_le_add_index _ _).trans
          (constant_depth_weight_filtration_mono exists_weighted_homogeneous_monic_relation)) hb)
    have h4 := Submodule.mul_mem_mul h_loc_3471 trace_bound_of_entry_bounds
    rw [mul_assoc] at h4
    rw [show t ^ r * (t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (disjoint_average_norm_dist_bounds p (fun _ : Fin 2 =>
        m + 1) K h₀)) =
      t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (disjoint_average_norm_dist_bounds p (fun _ : Fin 2 => m + 1) K
          h₀) * t ^ r from
      mul_comm _ _]
    exact hle h4

end ExplicitBounds_1.EffectiveSubspace_1
