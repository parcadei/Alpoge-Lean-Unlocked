module
public import P.DifferentialGenericPoint_M06456
public import P.ExistsUniformTraceBound_M44118
public import P.MemIffSupportWeightLe_M28137
public import P.TruncateEqIffCoeffEq_M14500
public import Q.ArithmeticAction_M31110
public import Q.ExistsBoundedCounterexampleCondition_M18194

@[expose] public section

noncomputable section
namespace w_arith.V.local_taylor_congruence
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.ArithmeticReduction
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)

namespace PolynomialCoordinates

section Tower
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) (κ : AdmissiblePolynomialFamily Φ B s)

theorem tower_mul {R : Type} [CommRing R] (v w : Φ → R) (u : Bool → Rˣ) :
    κ.tower_1 𝓜 (v * w) u = κ.tower_1 𝓜 v u * κ.tower_1 𝓜 w 1 := by
  funext i
  rcases i with (_ | g) | (_ | i) | i <;> simp [AdmissiblePolynomialFamily.tower_1] <;> ring

theorem weighted_lower_bound_mul {R : Type} [CommRing R] (l D : ℕ) (v w : Φ → R) (u : Bool → Rˣ) :
    κ.local_exponent_sum_sub_correction 𝓜 l D (v * w) u = κ.local_exponent_sum_sub_correction 𝓜 l D v u * κ.local_exponent_sum_sub_correction 𝓜 l D w 1 := by
  simp [AdmissiblePolynomialFamily.local_exponent_sum_sub_correction]
  ring

theorem weighted_bound_add_degree {R : Type} [CommRing R] (l D D' : ℕ) (v : Φ → R) (u : Bool → Rˣ) :
    κ.local_exponent_sum_sub_correction 𝓜 l (D + D') v u = κ.local_exponent_sum_sub_correction 𝓜 l D v u * v κ.top ^ D' := by
  simp only [AdmissiblePolynomialFamily.local_exponent_sum_sub_correction, pow_add]
  ring

theorem map_tower_entry {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (v : Φ → R) (u : Bool → Rˣ)
    (i : Tow_100 Φ s) : κ.tower_1 𝓜 (fun g => f (v g)) (fun b => Units.map f (u b)) i = f (κ.tower_1 𝓜 v u i) := by
  rcases i with (_ | g) | (_ | i) | i <;> simp [AdmissiblePolynomialFamily.tower_1, ← map_zpow]

theorem map_weighted_lower_bound {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (l D : ℕ) (v : Φ → R) (u : Bool → Rˣ) :
    κ.local_exponent_sum_sub_correction 𝓜 l D (fun g => f (v g)) (fun b => Units.map f (u b)) = f (κ.local_exponent_sum_sub_correction 𝓜 l D v u) := by
  simp [AdmissiblePolynomialFamily.local_exponent_sum_sub_correction, ← map_inv, ← map_pow]

theorem truncate_eq_of_truncate_eq {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (n : ℕ) {v v' : Φ → WittVector p R}
    (u : Bool → (WittVector p R)ˣ) (h : ∀ g, WittVector.truncate n (v g) = WittVector.truncate n (v' g))
    (i : Tow_100 Φ s) : WittVector.truncate n (κ.tower_1 𝓜 v u i) = WittVector.truncate n (κ.tower_1 𝓜 v' u i) := by
  rcases i with (_ | g) | (_ | i) | i <;> simp [AdmissiblePolynomialFamily.tower_1, h]

theorem witt_constant_coeff_weight_formula {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (l D : ℕ) (v : Φ → WittVector p R)
    (u : Bool → (WittVector p R)ˣ) : (κ.local_exponent_sum_sub_correction 𝓜 l D v u).coeff 0 = (v (𝓜.normalized_coordinate_ratio κ.frame)).coeff 0 ^ l *
      (v κ.top).coeff 0 ^ D * ((((u κ.side)⁻¹ ^ κ.N : (WittVector p R)ˣ) : WittVector p R)).coeff 0 := by
  simp only [AdmissiblePolynomialFamily.local_exponent_sum_sub_correction, ← WittVector.constantCoeff_apply, map_mul, map_pow]
end Tower

section Weight
variable (p : ℕ)

def relation_term_weight_2 {ι : Type} {dep : ι → ℕ} (a : Mat_100 dep) : ℤ :=
  Finsupp.weight (fun v : RelationTerm dep => (p : ℤ) ^ v.1.2) a

theorem multi_index_weight_add {ι : Type} {dep : ι → ℕ} (a b : Mat_100 dep) :
    relation_term_weight_2 p (a + b) = relation_term_weight_2 p a + relation_term_weight_2 p b := map_add _ _ _

theorem multi_index_weight_zero {ι : Type} {dep : ι → ℕ} : relation_term_weight_2 p (0 : Mat_100 dep) = 0 := map_zero _

variable [Fact p.Prime]

theorem scaled_weight_eq_weights {ι : Type} (n : ℕ) (a : Mat_100 fun _ : ι => n) :
    finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ n = p * (relation_term_weight_2 p a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [finrank_adjoin_le_card_of_galois_labels, relation_term_weight_2, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul, Finset.mul_sum,
    nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply, one_mul, exists_monic_division_degree_bound]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem normalized_weight_le_iff {ι : Type} {n : ℕ} (hn : 0 < n) (a : Mat_100 fun _ : ι => n) (k : ℝ) :
    finrank_adjoin_le_card_of_galois_labels p 1 a ≤ k ↔ (relation_term_weight_2 p a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e := scaled_weight_eq_weights p n a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at e
  have e' : (relation_term_weight_2 p a : ℝ) = finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← e]; ring)
  rw [Nat.add_sub_cancel, e']
  exact ⟨fun h => mul_le_mul_of_nonneg_right h (pow_pos hp m).le, fun h => le_of_mul_le_mul_right h (pow_pos hp m)⟩

theorem constant_mem_weight_filtration {K ι : Type} [CommRing K] {dep : ι → ℕ} (c : K) : (C c : Pol_101 K dep) ∈ weight_filtration_1 p dep K 1 0 := by
  classical
  rw [mem_iff_support_weight_le]
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]; exact (map_zero _).le
  · exact absurd rfl ha
end Weight

section Filtration
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {Φ ι κ : Type} (n : ℕ) (N : ℝ)

def iterated_coordinate_submodule (x : ℤ) : AddSubgroup (Pol_101 (Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  carrier := {G | ∀ J a, (G.coeff J).coeff a ∈ weight_filtration_1 p _ K 1 (N * finrank_adjoin_le_card_of_galois_labels p 1 J) ∧
    (x < relation_term_weight_2 p a → (G.coeff J).coeff a = 0)}
  zero_mem' := fun J a => ⟨by simp, fun _ => by simp⟩
  add_mem' := fun {G H} hG hH J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add]; exact add_mem (hG J a).1 (hH J a).1
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, (hG J a).2 h, (hH J a).2 h, add_zero]
  neg_mem' := fun {G} hG J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [coeff_neg, coeff_neg]; exact neg_mem (hG J a).1
    · rw [coeff_neg, coeff_neg, (hG J a).2 h, neg_zero]

variable {p n N}

theorem constant_depth_mem_polynomial_space {h : Pol_101 K fun _ : Φ => n} (hh : h ∈ weight_filtration_1 p _ K 1 0) {x : ℤ} (hx : 0 ≤ x) :
    (C (C h) : Pol_101 (Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ iterated_coordinate_submodule p n N x := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with blo_104
  · rw [coeff_C]
    split_ifs with ha
    · subst blo_104 ha
      refine ⟨by simpa [finrank_adjoin_le_card_of_galois_labels] using hh, fun h => ?_⟩
      rw [multi_index_weight_zero] at h
      exact absurd hx (not_le.2 h)
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

theorem nested_variable_mem_filtration {P : Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : κ => n} (hP : ∀ J, P.coeff J ∈ weight_filtration_1 p _ K 1 (N * finrank_adjoin_le_card_of_galois_labels p 1 J)) :
    (MvPolynomial.map C P : Pol_101 (Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ iterated_coordinate_submodule p n N 0 := by
  classical
  intro J a
  rw [coeff_map, coeff_C]
  split_ifs with ha
  · subst ha
    exact ⟨hP J, fun h => absurd h (by rw [multi_index_weight_zero]; exact lt_irrefl 0)⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩

theorem nested_variable_mem_weight_piece (v : RelationTerm fun _ : ι => n) :
    (C (X v) : Pol_101 (Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ iterated_coordinate_submodule p n N ((p : ℤ) ^ v.1.2) := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with blo_104
  · subst blo_104
    rw [coeff_X]
    split_ifs with ha
    · exact ⟨by simpa [finrank_adjoin_le_card_of_galois_labels] using constant_mem_weight_filtration p (1 : K),
        fun h => absurd h (by subst ha; simp [relation_term_weight_2, Finsupp.weight_single])⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

variable (p n N) in
def iterated_polynomial_filtration : MultivariatePolynomial_2.Mri_100 (Pol_101 (Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  F := iterated_coordinate_submodule p n N
  one := by simpa using constant_depth_mem_polynomial_space (ι := ι) (κ := κ) (N := N) (constant_mem_weight_filtration p (1 : K)) le_rfl
  mul := by
    classical
    intro x y G H hG hH J a
    rw [coeff_mul, coeff_sum]
    refine ⟨sum_mem fun q hq => ?_, fun h => Finset.sum_eq_zero fun q hq => ?_⟩
    · rw [coeff_mul]
      refine sum_mem fun r _ => ?_
      have blo_104 := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have := mul_mem_weight_filtration_add_2 (hG q.1 r.1).1 (hH q.2 r.2).1
      rwa [← mul_add, ← support_partial_degree_add, blo_104] at this
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, multi_index_weight_add] at h
      rcases lt_or_ge x (relation_term_weight_2 p r.1) with h1 | h1
      · rw [(hG q.1 r.1).2 h1, zero_mul]
      · rw [(hH q.2 r.2).2 (by linarith), mul_zero]

theorem iterated_filtration_monotone : Monotone (iterated_polynomial_filtration (K := K) (Φ := Φ) (ι := ι) (κ := κ) p n N).F :=
  fun _ _ hxy _ hG J a => ⟨(hG J a).1, fun h => (hG J a).2 (lt_of_le_of_lt hxy h)⟩

theorem constant_mem_filtration_zero (c : K) :
    algebraMap K (Pol_101 (Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c ∈ (iterated_polynomial_filtration p n N).F 0 := by
  have : algebraMap K (Pol_101 (Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c = C (C (C c)) := rfl
  rw [this]
  exact constant_depth_mem_polynomial_space (constant_mem_weight_filtration p c) le_rfl

theorem pow_mem_filtration_zero {S : Type} [CommRing S] (Ψ : MultivariatePolynomial_2.Mri_100 S) {a : S} (ha : a ∈ Ψ.F 0) (r : ℕ) : a ^ r ∈ Ψ.F 0 := by
  induction r with
  | zero => simpa using Ψ.one
  | succ r ih => simpa [pow_succ] using Ψ.mul ih ha
end Filtration

section Universal
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {γ Φ B : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B)
  (κ : AdmissiblePolynomialFamily Φ B s) (n : ℕ)

def extend_witt_coordinate_lift (ρ : WittCoordinateLift p Φ (Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : Fin s => n)) :
    WittCoordinateLift p Φ (Pol_101 (Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : Tow_100 Φ s => n) fun _ : Fin s => n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)

def constant_witt_coordinate_lift : WittCoordinateLift p (Tow_100 Φ s) (Pol_101 (Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : Tow_100 Φ s => n) fun _ : Fin s => n) :=
  WittCoordinateLift.map C (exists_universal_support_polynomial p (fun _ : Tow_100 Φ s => n) (Pol_101 K fun _ : Φ => n))

def witt_tower_polynomial (l E : ℕ) (ρ : WittCoordinateLift p Φ (Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : Fin s => n)) (R : Pol_101 K fun _ : Tow_100 Φ s => n) :
    Pol_101 (Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : Tow_100 Φ s => n) fun _ : Fin s => n :=
  (κ.local_exponent_sum_sub_correction 𝓜 l E (extend_witt_coordinate_lift p n ρ) 1).coeff 0 ^ p ^ (n - 1) * ev K _ (constant_witt_coordinate_lift p n * κ.tower_1 𝓜 (extend_witt_coordinate_lift p n ρ) 1) R

variable {p} in
theorem witt_coefficient_filtration_bound_1 {S : Type} [CommRing S] {Ψ : MultivariatePolynomial_2.Mri_100 S} {m : ℕ} {w : Φ → WittVector p S}
    (hw : ∀ f, MultivariatePolynomial_2.witt_coefficient_condition Ψ 0 m (w f)) (i : Tow_100 Φ s) : MultivariatePolynomial_2.witt_coefficient_condition Ψ 0 m (κ.tower_1 𝓜 w 1 i) := by
  rcases i with (_ | g) | (_ | i) | i
  · simpa [AdmissiblePolynomialFamily.tower_1] using hw (𝓜.inv κ.top)
  · simpa [AdmissiblePolynomialFamily.tower_1] using (hw g).mul (hw (𝓜.inv κ.top))
  · simpa [AdmissiblePolynomialFamily.tower_1] using (MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer : MultivariatePolynomial_2.witt_coefficient_condition Ψ 0 m (1 : WittVector p S))
  · simpa [AdmissiblePolynomialFamily.tower_1] using hw (𝓜.fr κ.frame i)
  · simpa [AdmissiblePolynomialFamily.tower_1] using hw (𝓜.inv (𝓜.fr κ.frame i))

variable {p κ n} in
theorem polynomial_atlas_rank_bound (hn : 0 < n) (N : ℝ) (ρ : WittCoordinateLift p Φ (Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : Fin s => n))
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weight_filtration_1 p _ K 1 (N * finrank_adjoin_le_card_of_galois_labels p 1 J)) (l E k : ℕ)
    (R : Pol_101 K fun _ : Tow_100 Φ s => n) (hR : R ∈ weight_filtration_1 p _ K 1 k) :
    witt_tower_polynomial p 𝓜 κ n l E ρ R ∈ (iterated_polynomial_filtration p n N).F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := iterated_polynomial_filtration (K := K) (Φ := Φ) (ι := Tow_100 Φ s) (κ := Fin s) p n N
  have hw : ∀ f, MultivariatePolynomial_2.witt_coefficient_condition Ψ 0 (n - 1) (extend_witt_coordinate_lift p n ρ f) := fun f =>
    MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer.add fun j hj => by
      rw [WittVector.map_coeff, zero_mul]
      exact nested_variable_mem_filtration (hρ f j (by omega))
  have int_109 : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition Ψ 1 (n - 1) (constant_witt_coordinate_lift p n i) := fun i j hj => by
    rw [constant_witt_coordinate_lift, WittCoordinateLift.map, WittVector.map_coeff, MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt (by omega : j < n), one_mul]
    exact nested_variable_mem_weight_piece _
  have hg : MultivariatePolynomial_2.witt_coefficient_condition Ψ 0 (n - 1) (κ.local_exponent_sum_sub_correction 𝓜 l E (extend_witt_coordinate_lift p n ρ) 1) := by
    simp only [AdmissiblePolynomialFamily.local_exponent_sum_sub_correction, Pi.one_apply, inv_one, one_pow, Units.val_one, mul_one]
    exact (((hw _).pow l).mul ((hw _).pow E)).ideal_morphism_transport (by ring)
  have h_loc_16210 : (κ.local_exponent_sum_sub_correction 𝓜 l E (extend_witt_coordinate_lift p n ρ) 1).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    pow_mem_filtration_zero Ψ (by simpa using hg 0 (Nat.zero_le _)) _
  have hz : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition Ψ 1 (n - 1) (constant_witt_coordinate_lift p n i * κ.tower_1 𝓜 (extend_witt_coordinate_lift p n ρ) 1 i) := fun i =>
    ((int_109 i).mul (witt_coefficient_filtration_bound_1 𝓜 κ hw i)).ideal_morphism_transport (by ring)
  have exi_115 : ev K _ (constant_witt_coordinate_lift p n * κ.tower_1 𝓜 (extend_witt_coordinate_lift p n ρ) 1) R ∈ Ψ.F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
    refine MultivariatePolynomial_2.Mri_100.aeval_mem_complexity_filtration Ψ iterated_filtration_monotone constant_mem_filtration_zero (fun v => (p : ℤ) ^ v.1.2) _ _ R (fun v _ => ?_)
      fun a ha => ?_
    · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
      rw [one_mul] at this
      exact this
    · have := (normalized_weight_le_iff p hn a k).1 (mem_iff_support_weight_le.1 hR a ha)
      change relation_term_weight_2 p a ≤ _
      exact_mod_cast this
  unfold witt_tower_polynomial
  simpa only [zero_add] using Ψ.mul h_loc_16210 exi_115
end Universal

section Clear
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {γ Φ B : Type} [Fintype Φ] {s : ℕ}
  (𝓜 : ProjectiveImageCriterion γ s Φ B) (κ : AdmissiblePolynomialFamily Φ B s)

def tower_coordinate_hom (n : ℕ) : Pol_101 K (fun _ : Option Φ => n) →ₐ[K] Pol_101 K fun _ : Tow_100 Φ s => n :=
  ev K _ fun o => exists_universal_support_polynomial p (fun _ : Tow_100 Φ s => n) K (Sum.inl o)

variable {p} in
theorem eval_witt_atlas_transform {n : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : WittCoordinateLift p (Tow_100 Φ s) S)
    (X : Pol_101 K fun _ : Option Φ => n) : ev K _ z (tower_coordinate_hom p n X) = ev K _ (fun o => z (Sum.inl o)) X := by
  have h : (ev K _ z).comp (tower_coordinate_hom (s := s) p n) = ev K _ (fun o => z (Sum.inl o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, tower_coordinate_hom, ev_variable]
    rw [MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt (dep := fun _ : Tow_100 Φ s => n) (l := Sum.inl v.1.1) v.2, ev_variable]
    rfl
  exact DFunLike.congr_fun h X

variable {p} in
theorem weight_filtration_transform {n : ℕ} (hn : 0 < n) {X : Pol_101 K fun _ : Option Φ => n} {c : ℝ} (hX : X ∈ weight_filtration_1 p _ K 1 c) :
    tower_coordinate_hom (s := s) p n X ∈ weight_filtration_1 p _ K 1 c := by
  have h : aeval (fun v : RelationTerm (fun _ : Option Φ => n) =>
      (exists_universal_support_polynomial p (fun _ : Tow_100 Φ s => n) K (Sum.inl v.1.1)).coeff v.1.2) X ∈
      (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v : RelationTerm (fun _ : Tow_100 Φ s => n) => (p : ℤ) ^ v.1.2).F ⌊c * (p : ℝ) ^ (n - 1)⌋ := by
    refine MultivariatePolynomial_2.Mri_100.aeval_mem_complexity_filtration _ (MultivariatePolynomial_2.monotone_weight_filtration _) (fun a => by rw [MvPolynomial.algebraMap_eq]; exact MultivariatePolynomial_2.constant_mem_weight_zero_2 _ a)
      (fun v : RelationTerm (fun _ : Option Φ => n) => (p : ℤ) ^ v.1.2) _ _ X (fun v _ => ?_) fun a ha => ?_
    · rw [MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt v.2]
      exact MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration _ _
    · exact Int.le_floor.2 (by exact_mod_cast (normalized_weight_le_iff p hn a c).1 (mem_iff_support_weight_le.1 hX a ha))
  have e : tower_coordinate_hom (s := s) p n X = aeval (fun v : RelationTerm (fun _ : Option Φ => n) =>
      (exists_universal_support_polynomial p (fun _ : Tow_100 Φ s => n) K (Sum.inl v.1.1)).coeff v.1.2) X := rfl
  rw [e, mem_iff_support_weight_le]
  intro b hb
  rw [normalized_weight_le_iff p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)

variable {p 𝓜 κ} in
theorem coefficient_vanishes_of_weight_bound (clear : mv_polynomial_degree_condition_3) {n : ℕ} (hn : 0 < n) (c k : ℕ)
    (H : Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : Tow_100 Φ s => n)
    (hH : ∀ a, H.coeff a ∈ weight_filtration_1 p _ K 1 c ∧ ((k : ℤ) * (p : ℤ) ^ (n - 1) < relation_term_weight_2 p a → H.coeff a = 0)) :
    ∃ R' : Pol_101 K (fun _ : Tow_100 Φ s => n), R' ∈ weight_filtration_1 p _ K 1 (k + n * c : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (v : WittCoordinateLift p Φ S) (u : Bool → (WittVector p S)ˣ),
        ev K _ (κ.tower_1 𝓜 v u) R' = ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * c) *
          aevalTower (ev K _ v) (fun x => (κ.tower_1 𝓜 v u x.1.1).coeff x.1.2) H := by
  classical
  have hc := fun (h : Pol_101 K fun _ : Φ => n) (hh : h ∈ weight_filtration_1 p _ K 1 c) => clear p K Φ n c h hn hh
  choose admissible_parameter_pair h_loc_23105 h_arg_4814 using hc
  refine ⟨∑ a ∈ H.support, monomial a 1 * tower_coordinate_hom p n (admissible_parameter_pair (H.coeff a) (hH a).1), sum_mem fun a ha => ?_, ?_⟩
  · have hk : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ k := by
      rw [normalized_weight_le_iff p hn]
      by_contra h'
      exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
    have h1 : (monomial a 1 : Pol_101 K fun _ : Tow_100 Φ s => n) ∈ weight_filtration_1 p _ K 1 k := by
      rw [mem_iff_support_weight_le]
      intro b hb
      rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      rw [hb]
      exact hk
    have h2 := weight_filtration_transform (s := s) hn (c := ((n * c : ℕ) : ℝ))
      (mem_iff_support_weight_le.2 fun b hb => le_of_eq (mem_weighted_polynomial_subspace_iff.1 (h_loc_23105 (H.coeff a) (hH a).1) b hb))
    simpa using mul_mem_weight_filtration_add_2 h1 h2
  · intro S _ _ v u
    have hm : ∀ (a : Mat_100 fun _ : Tow_100 Φ s => n) (r : Pol_101 K fun _ : Φ => n),
        aevalTower (ev K _ v) (fun x => (κ.tower_1 𝓜 v u x.1.1).coeff x.1.2) (monomial a r) =
          ev K _ v r * ev K _ (κ.tower_1 𝓜 v u) (monomial a 1) := fun a r => by
      change eval₂ (ev K (fun _ : Φ => n) v).toRingHom (fun x : RelationTerm (fun _ : Tow_100 Φ s => n) =>
        (κ.tower_1 𝓜 v u x.1.1).coeff x.1.2) (monomial a r) = _
      simp only [eval₂_monomial, ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [map_sum]
    conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (fun o : Option Φ => κ.tower_1 𝓜 v u (Sum.inl o)) = fun o => o.elim 1 v * v (𝓜.inv κ.top) := rfl
    rw [map_mul, eval_witt_atlas_transform, e, h_arg_4814 _ _ S (v (𝓜.inv κ.top)) v, hm]
    ring
end Clear

end PolynomialCoordinates
end w_arith.V.local_taylor_congruence
