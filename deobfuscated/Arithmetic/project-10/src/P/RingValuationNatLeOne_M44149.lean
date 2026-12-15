module
public import P.AuxiliaryCondition_M10469
public import Mathlib.NumberTheory.RamificationInertia.Galois

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc
open Polynomial NumberField IsDedekindDomain w_arith.exists_symplectic_action_with_shift.Core

section
variable {L : Type} [Field L] [NumberField L] (w : IntegralFieldRealization L)

def incident_edge_action_1 (g : L ≃ₐ[ℚ] L) : 𝓞 L →+ 𝓞 L where
  toFun x := g • x - x
  map_zero' := by simp
  map_add' a b := by rw [smul_add]; abel

def galois_action_on_integers (g : L ≃ₐ[ℚ] L) : 𝓞 L →+ L := (algebraMap (𝓞 L) L).toAddMonoidHom.comp (incident_edge_action_1 g)

def galois_integer_subgroup (g : L ≃ₐ[ℚ] L) : AddSubgroup (𝓞 L) := w.asIdeal.toAddSubgroup.comap (incident_edge_action_1 g)

def fixed_integer_subgroup (H : Subgroup (L ≃ₐ[ℚ] L)) : AddSubgroup (𝓞 L) where
  carrier := {x | ∀ h ∈ H, h • x = x}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    intro h hh
    rw [smul_add, ha h hh, hb h hh]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro h _
    exact smul_zero h
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    intro h hh
    rw [smul_neg, ha h hh]

theorem algebra_map_galois_smul (g : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    algebraMap (𝓞 L) L (g • x) = g (algebraMap (𝓞 L) L x) := rfl

theorem mem_inertia_ideal_iff {g : L ≃ₐ[ℚ] L} {x : 𝓞 L} : x ∈ galois_integer_subgroup w g ↔ g • x - x ∈ w.asIdeal := Iff.rfl

theorem mem_fixed_integers_iff {H : Subgroup (L ≃ₐ[ℚ] L)} {x : 𝓞 L} : x ∈ fixed_integer_subgroup H ↔ ∀ h ∈ H, h • x = x :=
  Iff.rfl

theorem galois_difference_apply (g : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    galois_action_on_integers g x = g (algebraMap (𝓞 L) L x) - algebraMap (𝓞 L) L x := by
  show algebraMap (𝓞 L) L (g • x - x) = _
  rw [map_sub, algebra_map_galois_smul]

theorem valuation_integer_le_one_1 (x : 𝓞 L) : w.valuation L (algebraMap (𝓞 L) L x) ≤ 1 :=
  HeightOneSpectrum.valuation_le_one w x

theorem valuation_conjugate_integer_le_one (g : L ≃ₐ[ℚ] L) (x : 𝓞 L) : w.valuation L (g (algebraMap (𝓞 L) L x)) ≤ 1 := by
  rw [← algebra_map_galois_smul]
  exact valuation_integer_le_one_1 w _

theorem ring_valuation_nat_le_one (q : ℕ) : w.valuation L (q : L) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) q]
  exact valuation_integer_le_one_1 w _

theorem domain_vector_of_integral_1 (q : ℕ) (x : 𝓞 L) : domain_vector_condition w q 0 (algebraMap (𝓞 L) L x) := by
  show w.valuation L _ ≤ w.valuation L ((q : L) ^ (0 : ℤ))
  rw [zpow_zero, map_one]
  exact valuation_integer_le_one_1 w x

theorem galois_image_domain_zero (q : ℕ) (g : L ≃ₐ[ℚ] L) (x : 𝓞 L) : domain_vector_condition w q 0 (galois_action_on_integers g x) :=
  domain_vector_of_integral_1 w q (incident_edge_action_1 g x)

theorem valuation_pow_le_of_domain_vector (q C : ℕ) (N : ℤ) (h0 : 0 ≤ N) (hN : N ≤ C) (y : L)
    (h : ¬ domain_vector_condition w q N y) : w.valuation L ((q : L) ^ C) ≤ w.valuation L y := by
  lift N to ℕ using h0
  unfold domain_vector_condition at h
  rw [not_le, zpow_natCast] at h
  refine le_trans ?_ h.le
  rw [map_pow, map_pow]
  exact pow_le_pow_right_of_le_one' (ring_valuation_nat_le_one w q) (by exact_mod_cast hN)

theorem preserves_valuation_of_congruent (g : L ≃ₐ[ℚ] L) (hg : ∀ x : 𝓞 L, g • x - x ∈ w.asIdeal) : preserves_valuation_subring w g := by
  intro y hy
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer (K := L) (v := w) y hy
  have hd : (d : 𝓞 L) ∉ w.asIdeal := d.prop
  have hgd : g • (d : 𝓞 L) ∉ w.asIdeal := fun h => hd (by
    simpa using sub_mem h (hg (d : 𝓞 L)))
  have h1 : g y * g (algebraMap (𝓞 L) L d) = g (algebraMap (𝓞 L) L n) := by rw [← map_mul, hnd]
  have key : (g y - y) * algebraMap (𝓞 L) L ((d : 𝓞 L) * g • (d : 𝓞 L)) =
      algebraMap (𝓞 L) L ((g • n - n) * d - n * (g • (d : 𝓞 L) - d)) := by
    have e1 : algebraMap (𝓞 L) L (g • (d : 𝓞 L)) = g (algebraMap (𝓞 L) L d) := rfl
    have e2 : algebraMap (𝓞 L) L (g • n) = g (algebraMap (𝓞 L) L n) := rfl
    simp only [map_mul, map_sub, e1, e2]
    linear_combination (algebraMap (𝓞 L) L d) * h1 - g (algebraMap (𝓞 L) L d) * hnd
  have wed_100 : w.valuation L (algebraMap (𝓞 L) L ((d : 𝓞 L) * g • (d : 𝓞 L))) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)).mpr
      fun h => (w.isPrime.mem_or_mem h).elim hd hgd
  have hlt : w.valuation L (algebraMap (𝓞 L) L ((g • n - n) * d - n * (g • (d : 𝓞 L) - d))) < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w
    ((g • n - n) * d - n * (g • (d : 𝓞 L) - d))).mpr
    (sub_mem (Ideal.mul_mem_right _ _ (hg n)) (Ideal.mul_mem_left _ _ (hg (d : 𝓞 L))))
  rw [← key, map_mul, wed_100, mul_one] at hlt
  exact hlt

theorem exists_not_congruent_of_not_preserves (g : L ≃ₐ[ℚ] L) (hg : ¬ preserves_valuation_subring w g) :
    ∃ x : 𝓞 L, g • x - x ∉ w.asIdeal := by
  by_contra h
  push Not at h
  exact hg (preserves_valuation_of_congruent w g h)

theorem smul_mem_conjugate_ideal (q : ℕ) (hq : Over w q) (g : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    q • x ∈ galois_integer_subgroup w g := by
  show incident_edge_action_1 g (q • x) ∈ w.asIdeal
  rw [map_nsmul, nsmul_eq_mul]
  exact Ideal.mul_mem_right _ _ hq.2

open Classical in
theorem exists_fixed_orbit_coeff (H : Subgroup (L ≃ₐ[ℚ] L)) [Fintype H] (θ : 𝓞 L) (k : ℕ) :
    ∃ z ∈ fixed_integer_subgroup H, algebraMap (𝓞 L) L z =
      (∏ h : H, (X - C ((h : L ≃ₐ[ℚ] L) (algebraMap (𝓞 L) L θ)))).coeff k := by
  set P := ∏ h : H, (X - C ((h : L ≃ₐ[ℚ] L) (algebraMap (𝓞 L) L θ))) with hP
  set Q : (𝓞 L)[X] := ∏ h : H, (X - C ((h : L ≃ₐ[ℚ] L) • θ)) with hQ
  have hPQ : P = Q.map (algebraMap (𝓞 L) L) := by
    simp only [hP, hQ, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, algebra_map_galois_smul]
  have h_mem_1704 : ∀ h ∈ H, P.map (h : L →+* L) = P := by
    intro h hh
    rw [hP, Polynomial.map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft (⟨h, hh⟩ : H)) _ _ (fun x => ?_)
    simp [AlgEquiv.mul_apply]
  refine ⟨Q.coeff k, (mem_fixed_integers_iff).2 fun h hh => ?_, by rw [hPQ, Polynomial.coeff_map]⟩
  apply RingOfIntegers.coe_injective
  have e := congrArg (fun p => Polynomial.coeff p k) (h_mem_1704 h hh)
  simp only [Polynomial.coeff_map] at e
  have hz : algebraMap (𝓞 L) L (Q.coeff k) = P.coeff k := by rw [hPQ, Polynomial.coeff_map]
  change algebraMap (𝓞 L) L (h • Q.coeff k) = algebraMap (𝓞 L) L (Q.coeff k)
  rw [algebra_map_galois_smul, hz]
  exact e

open Classical in
theorem galois_separation_estimate (hI : dedekind_domain_extension_condition) [IsGalois ℚ L] {ι : Type} [Fintype ι] (Φ : EquivariantFiltrationFamily L ι) (q C : ℕ)
    (y : 𝓞 L) (hfix : y ∈ fixed_integer_subgroup (MulAction.stabilizer (L ≃ₐ[ℚ] L) (Φ.ρ Φ.i₀)))
    (hsep : ∀ γ ∉ MulAction.stabilizer (L ≃ₐ[ℚ] L) (Φ.ρ Φ.i₀),
      w.valuation L ((q : L) ^ C) ≤ w.valuation L (γ (algebraMap (𝓞 L) L y) - algebraMap (𝓞 L) L y)) :
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, domain_vector_condition w q 0 (aeval (Φ.ρ i) a)) ∧
      ∀ i ≠ Φ.i₀, w.valuation L ((q : L) ^ C) ≤ w.valuation L (aeval (Φ.ρ i) a - aeval (Φ.ρ Φ.i₀) a) := by
  set H := MulAction.stabilizer (L ≃ₐ[ℚ] L) (Φ.ρ Φ.i₀)
  have hmem : ∀ g : L ≃ₐ[ℚ] L, g ∈ H ↔ g (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀ := fun g => MulAction.mem_stabilizer_iff
  have h_loc_1582 : ∀ h ∈ H, h (algebraMap (𝓞 L) L y) = algebraMap (𝓞 L) L y := fun h hh => by
    rw [← algebra_map_galois_smul, (mem_fixed_integers_iff).1 hfix h hh]
  set Y : L := algebraMap (𝓞 L) L y
  have h_le_5179 : w.valuation L ((q : L) ^ C) ≤ 1 := by
    rw [map_pow]
    simpa using pow_le_pow_right_of_le_one' (ring_valuation_nat_le_one w q) (Nat.zero_le C)
  obtain ⟨c, hc, hc1⟩ : ∃ c : ℚ, w.valuation L ((c : L) - Y) = 1 ∧ w.valuation L (c : L) ≤ 1 := by
    by_cases h1 : w.valuation L Y = 1
    · exact ⟨0, by simp [h1], by simp⟩
    · refine ⟨1, ?_, by simp⟩
      rw [Rat.cast_one]
      exact Valuation.map_one_sub_of_lt _ (lt_of_le_of_ne (valuation_integer_le_one_1 w y) h1)
  have key : ∀ γ δ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = δ (Φ.ρ Φ.i₀) → γ Y = δ Y := by
    intro γ δ h
    have hm : δ⁻¹ * γ ∈ H := by
      rw [hmem, AlgEquiv.mul_apply, h, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    calc γ Y = (δ * (δ⁻¹ * γ)) Y := by rw [mul_inv_cancel_left]
      _ = δ ((δ⁻¹ * γ) Y) := AlgEquiv.mul_apply _ _ _
      _ = δ Y := by rw [h_loc_1582 _ hm]
  let y' : ι → L := fun i =>
    if hi : ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ i then (Classical.choose hi) Y else (c : L)
  have hequiv : ∀ (γ : L ≃ₐ[ℚ] L) i j, γ (Φ.ρ i) = Φ.ρ j → γ (y' i) = y' j := by
    intro γ i j hij
    by_cases hi : ∃ δ : L ≃ₐ[ℚ] L, δ (Φ.ρ Φ.i₀) = Φ.ρ i
    · have hj : ∃ δ : L ≃ₐ[ℚ] L, δ (Φ.ρ Φ.i₀) = Φ.ρ j :=
        ⟨γ * Classical.choose hi, by rw [AlgEquiv.mul_apply, Classical.choose_spec hi, hij]⟩
      simp only [y', dite_eq_left hi, dite_eq_left hj]
      rw [← AlgEquiv.mul_apply]
      exact key _ _ (by rw [AlgEquiv.mul_apply, Classical.choose_spec hi, hij, Classical.choose_spec hj])
    · have hj : ¬ ∃ δ : L ≃ₐ[ℚ] L, δ (Φ.ρ Φ.i₀) = Φ.ρ j := by
        rintro ⟨δ, hδ⟩
        exact hi ⟨γ⁻¹ * δ, by
          rw [AlgEquiv.mul_apply, hδ, ← hij, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]⟩
      simp only [y', dite_eq_right hi, dite_eq_right hj, map_ratCast]
  obtain ⟨a, exists_weighted_homogeneous_monic_relation, com_102⟩ := hI L ι Φ y' hequiv
  have h0 : ∃ δ : L ≃ₐ[ℚ] L, δ (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀ := ⟨1, rfl⟩
  have hy0 : y' Φ.i₀ = Y := by
    simp only [y', dite_eq_left h0]
    exact (key _ 1 (by rw [Classical.choose_spec h0, AlgEquiv.one_apply])).trans (AlgEquiv.one_apply Y)
  refine ⟨a, exists_weighted_homogeneous_monic_relation, fun i => ?_, fun i hi => ?_⟩
  · rw [com_102 i]
    show w.valuation L (y' i) ≤ w.valuation L ((q : L) ^ (0 : ℤ))
    rw [zpow_zero, map_one]
    simp only [y']
    split_ifs with h
    · exact valuation_conjugate_integer_le_one w _ y
    · exact hc1
  · rw [com_102 i, com_102 Φ.i₀, hy0]
    simp only [y']
    split_ifs with h
    · apply hsep
      intro h_loc_17746
      rw [hmem] at h_loc_17746
      apply hi
      apply Φ.inj
      rw [← Classical.choose_spec h, h_loc_17746]
    · rw [hc]
      exact h_le_5179

open Classical in
theorem exists_integral_evaluations (hI : dedekind_domain_extension_condition) (hM : integral_witness_of_nontrivial_galois_action) (hL : admissible_sequence_family) (hD : homogeneous_test_restricted_valuation_condition) [IsGalois ℚ L]
    {ι : Type} [Fintype ι] (Φ : EquivariantFiltrationFamily L ι) (q : ℕ) (hq : Over w q) :
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, domain_vector_condition w q 0 (aeval (Φ.ρ i) a)) ∧
      ∀ i ≠ Φ.i₀, w.valuation L ((q : L) ^ ((Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4)) ≤
        w.valuation L (aeval (Φ.ρ i) a - aeval (Φ.ρ Φ.i₀) a) := by
  have := Fact.mk hq.1
  set H := MulAction.stabilizer (L ≃ₐ[ℚ] L) (Φ.ρ Φ.i₀)
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
  have h_ne_zero_496 : n = Fintype.card (L ≃ₐ[ℚ] L) := hn.trans Nat.card_eq_fintype_card
  obtain ⟨C1, integral_finset⟩ : ∃ C1, C1 = padicValNat q n + 1 := ⟨_, rfl⟩
  have h_le_2855 : C1 ≤ n + 1 := by
    have := (padicValNat_le_nat_log (p := q) n).trans (Nat.log_le_self q n)
    omega
  have hr1 : Fintype.card {g : L ≃ₐ[ℚ] L // g ≠ 1} ≤ n := h_ne_zero_496 ▸ Fintype.card_subtype_le _
  have rea_104 : Fintype.card {g : L ≃ₐ[ℚ] L // g ∉ H} ≤ n := h_ne_zero_496 ▸ Fintype.card_subtype_le _
  have hH : Nat.card H ≤ n := hn ▸ Subgroup.card_le_card_group H
  let e1 := (Fintype.equivFin {g : L ≃ₐ[ℚ] L // g ≠ 1}).symm
  obtain ⟨θ, hθ⟩ := hL L (𝓞 L) w q C1 _ (fun j => galois_action_on_integers (e1 j).1) 0 0 hq
    (fun j x => galois_image_domain_zero w q _ x) (fun j => by
      obtain ⟨y, hy, eva_108⟩ := hM L w q (e1 j).1 hq (e1 j).2
      have hy' : y ∈ integralClosure ℤ L := hy
      obtain ⟨x, rfl⟩ : ∃ x : 𝓞 L, algebraMap (𝓞 L) L x = y := ⟨⟨y, hy'⟩, rfl⟩
      refine ⟨x, ?_⟩
      show ¬ domain_vector_condition w q C1 (galois_action_on_integers (e1 j).1 x)
      rw [galois_difference_apply, integral_finset, hn, Nat.cast_add, Nat.cast_one]
      exact eva_108)
  have h_loc_10794 : ∀ g : L ≃ₐ[ℚ] L, g ∉ (⊥ : Subgroup (L ≃ₐ[ℚ] L)) →
      ¬ domain_vector_condition w q ((Fintype.card {g : L ≃ₐ[ℚ] L // g ≠ 1} * C1 : ℕ) : ℤ)
        (g (algebraMap (𝓞 L) L θ) - algebraMap (𝓞 L) L θ) := by
    intro g hg
    have hg1 : g ≠ 1 := fun h => hg (h ▸ Subgroup.one_mem _)
    have h := hθ (e1.symm ⟨g, hg1⟩)
    simpa [galois_difference_apply] using h
  have h_loc_289 := hD L w q (Fintype.card {g : L ≃ₐ[ℚ] L // g ≠ 1} * C1) ⊥ H (algebraMap (𝓞 L) L θ) hq
    bot_le (fun g => valuation_conjugate_integer_le_one w g θ) h_loc_10794
  obtain ⟨card_common_zeros_le_of_not_dvd, finite_group_eq⟩ : ∃ card_common_zeros_le_of_not_dvd, card_common_zeros_le_of_not_dvd = Nat.card H * (Fintype.card {g : L ≃ₐ[ℚ] L // g ≠ 1} * C1) := ⟨_, rfl⟩
  let e2 := (Fintype.equivFin {g : L ≃ₐ[ℚ] L // g ∉ H}).symm
  obtain ⟨y, hy⟩ := hL L (fixed_integer_subgroup H) w q card_common_zeros_le_of_not_dvd _ (fun j => (galois_action_on_integers (e2 j).1).comp (fixed_integer_subgroup H).subtype)
    0 0 hq (fun j x => galois_image_domain_zero w q _ x.1) (fun j => by
      obtain ⟨k, hk⟩ := h_loc_289 (e2 j).1 (e2 j).2
      obtain ⟨z, h_loc_14058, hz⟩ := exists_fixed_orbit_coeff H θ k
      refine ⟨⟨z, h_loc_14058⟩, ?_⟩
      show ¬ domain_vector_condition w q card_common_zeros_le_of_not_dvd (galois_action_on_integers (e2 j).1 z)
      rw [galois_difference_apply, hz, finite_group_eq]
      push_cast at hk ⊢
      convert hk)
  have hb : Fintype.card {g : L ≃ₐ[ℚ] L // g ∉ H} * card_common_zeros_le_of_not_dvd ≤ (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 := by
    rw [finite_group_eq, ← hn]
    calc Fintype.card {g : L ≃ₐ[ℚ] L // g ∉ H} * (Nat.card H * (Fintype.card {g : L ≃ₐ[ℚ] L // g ≠ 1} * C1))
        ≤ (n + 1) * ((n + 1) * ((n + 1) * (n + 1))) := by gcongr <;> omega
      _ = (n + 1) ^ 4 := by ring
  refine galois_separation_estimate w hI Φ q _ y.1 y.2 (fun γ hγ => ?_)
  have h := hy (e2.symm ⟨γ, hγ⟩)
  have h' : ¬ domain_vector_condition w q ((Fintype.card {g : L ≃ₐ[ℚ] L // g ∉ H} * card_common_zeros_le_of_not_dvd : ℕ) : ℤ)
      (γ (algebraMap (𝓞 L) L y.1) - algebraMap (𝓞 L) L y.1) := by
    simpa [galois_difference_apply] using h
  exact valuation_pow_le_of_domain_vector w q _ _ (by positivity) (by exact_mod_cast hb) _ h'

open Classical in
theorem exists_of_fixed_distinguished_root (hI : dedekind_domain_extension_condition) (hA : root_relation_place_condition) (h_loc_16229 : exists_orbit_coeff_diff_valuation_one) [IsGalois ℚ L]
    {ι : Type} [Fintype ι] (Φ : EquivariantFiltrationFamily L ι) (q : ℕ) (hq : Over w q) (hn : Nat.card (L ≃ₐ[ℚ] L) < q)
    (combine_arithmetic_bounds : ∀ h, preserves_valuation_subring w h → h (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀) :
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, domain_vector_condition w q 0 (aeval (Φ.ρ i) a)) ∧
      ∀ i ≠ Φ.i₀, w.valuation L ((q : L) ^ 0) ≤ w.valuation L (aeval (Φ.ρ i) a - aeval (Φ.ρ Φ.i₀) a) := by
  set H := MulAction.stabilizer (L ≃ₐ[ℚ] L) (Φ.ρ Φ.i₀)
  have hmem : ∀ g : L ≃ₐ[ℚ] L, g ∈ H ↔ g (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀ := fun g => MulAction.mem_stabilizer_iff
  have hcard : ((Finset.univ.filter (· ∉ H)).image (galois_integer_subgroup w)).card < q := by
    calc _ ≤ (Finset.univ.filter (· ∉ H)).card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card := Finset.card_filter_le _ _
      _ = Nat.card (L ≃ₐ[ℚ] L) := by rw [Finset.card_univ, Nat.card_eq_fintype_card]
      _ < q := hn
  have eva_108 : ∀ g ∉ H, galois_integer_subgroup w g ≠ ⊤ := by
    intro g hg htop
    obtain ⟨x, hx⟩ := exists_not_congruent_of_not_preserves w g (fun hi => hg ((hmem g).2 (combine_arithmetic_bounds g hi)))
    have hxm : x ∈ galois_integer_subgroup w g := by rw [htop]; exact AddSubgroup.mem_top x
    exact hx ((mem_inertia_ideal_iff w).1 hxm)
  obtain ⟨θ, hθ⟩ := hA (𝓞 L) q _ hq.1 hcard (by
    intro K hK
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hK
    exact ⟨eva_108 g (Finset.mem_filter.1 hg).2, fun x => smul_mem_conjugate_ideal w q hq g x⟩)
  have h_loc_10794 : ∀ g ∉ H, g • θ - θ ∉ w.asIdeal := fun g hg hm =>
    hθ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩)) ((mem_inertia_ideal_iff w).2 hm)
  have hU := h_loc_16229 L w H H (algebraMap (𝓞 L) L θ) le_rfl (fun g => valuation_conjugate_integer_le_one w g θ) (fun g hg => by
    rw [← algebra_map_galois_smul, ← map_sub]
    exact (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)).mpr (h_loc_10794 g hg))
  have hne2 : ∀ γ ∉ H, (galois_integer_subgroup w γ).comap (fixed_integer_subgroup H).subtype ≠ ⊤ := by
    intro γ hγ htop
    obtain ⟨k, hk⟩ := hU γ hγ
    obtain ⟨z, h_loc_14058, hz⟩ := exists_fixed_orbit_coeff H θ k
    have h_le_1494 : (⟨z, h_loc_14058⟩ : fixed_integer_subgroup H) ∈ (galois_integer_subgroup w γ).comap (fixed_integer_subgroup H).subtype := by
      rw [htop]; exact AddSubgroup.mem_top _
    have h2 : w.valuation L (algebraMap (𝓞 L) L (γ • z - z)) < 1 :=
      (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w (γ • z - z)).2 ((mem_inertia_ideal_iff w).1 h_le_1494)
    have h3 : w.valuation L (γ (algebraMap (𝓞 L) L z) - algebraMap (𝓞 L) L z) = 1 := by
      rw [hz]; convert hk
    rw [map_sub, algebra_map_galois_smul, h3] at h2
    exact lt_irrefl _ h2
  have h_le_1152 : ((Finset.univ.filter (· ∉ H)).image
      (fun γ => (galois_integer_subgroup w γ).comap (fixed_integer_subgroup H).subtype)).card < q := by
    calc _ ≤ (Finset.univ.filter (· ∉ H)).card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card := Finset.card_filter_le _ _
      _ = Nat.card (L ≃ₐ[ℚ] L) := by rw [Finset.card_univ, Nat.card_eq_fintype_card]
      _ < q := hn
  obtain ⟨y, hy⟩ := hA (fixed_integer_subgroup H) q _ hq.1 h_le_1152 (by
    intro K hK
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hK
    refine ⟨hne2 γ (Finset.mem_filter.1 hγ).2, fun x => ?_⟩
    show (fixed_integer_subgroup H).subtype (q • x) ∈ galois_integer_subgroup w γ
    rw [map_nsmul]
    exact smul_mem_conjugate_ideal w q hq γ _)
  refine galois_separation_estimate w hI Φ q 0 y.1 y.2 (fun γ hγ => ?_)
  have hy' : γ • y.1 - y.1 ∉ w.asIdeal := fun hm =>
    hy _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩)) ((mem_inertia_ideal_iff w).2 hm)
  have wed_100 : w.valuation L (algebraMap (𝓞 L) L (γ • y.1 - y.1)) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)).mpr hy'
  rw [pow_zero, map_one, ← algebra_map_galois_smul, ← map_sub, wed_100]

end

theorem number_field_arithmetic_condition_3 : dedekind_norm_bound_of_restricted_valuation := by
  unfold dedekind_norm_bound_of_restricted_valuation dedekind_norm_bound
  intro hI hA hM hL hD h_loc_16229 L _ _ _ ι _ Φ w q C hq hC
  rcases hC with rfl | ⟨rfl, hn, combine_arithmetic_bounds⟩
  · exact exists_integral_evaluations w hI hM hL hD Φ q hq
  · exact exists_of_fixed_distinguished_root w hI hA h_loc_16229 Φ q hq hn combine_arithmetic_bounds

end w_arith.exists_symplectic_action_with_shift.Loc
