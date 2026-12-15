module
public import P.DimensionDropOfLargeOrder_M61414
public import P.DegreeBoundedSub_M08846
public import P.ExistsPolynomialCommonDenominator_M53636

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.has_finite_place
open MvPolynomial nonzero_polynomial_principle_of_degree_bound

private theorem elimination_degree_bound_of_parameter_eqs {g q E C prime_level_bound l b d J k K e Z D : ℕ} (hK : K = 16 * g ^ 3)
    (he : e = K * J + Z)
    (number_field_polynomial_4 : 1 ≤ E) (hE : E ≤ 2 ^ g) (tangent_size_one_of_height_axioms : 1 ≤ q) (hq : q ≤ 2 ^ g) (hd : d ≤ g)
    (hD : D = E ^ (3 * K + 2) * (q ^ J) ^ K * (E ^ 4) ^ e)
    (int_109 : prime_level_bound * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * K + 2) * g ^ 3) < Z)
    (hk : l ^ k ≤ l * (C * D ^ d)) :
    prime_level_bound * (l ^ (k + b)) ^ g < 2 ^ (e * (K + 1)) := by
  have hD1 : 1 ≤ D := by
    rw [hD]
    exact Nat.mul_pos (Nat.mul_pos (pow_pos number_field_polynomial_4 _) (pow_pos (pow_pos tangent_size_one_of_height_axioms _) _))
      (pow_pos (pow_pos number_field_polynomial_4 _) _)
  have h_loc_10976 : D ≤ (2 ^ g) ^ (3 * K + 2 + J * K + 4 * e) := by
    calc D = E ^ (3 * K + 2) * (q ^ J) ^ K * (E ^ 4) ^ e := hD
      _ ≤ (2 ^ g) ^ (3 * K + 2) * ((2 ^ g) ^ J) ^ K * ((2 ^ g) ^ 4) ^ e := by gcongr
      _ = (2 ^ g) ^ (3 * K + 2 + J * K + 4 * e) := by ring
  have hA : (C * D ^ d) ^ g ≤ C ^ g * 2 ^ (g ^ 3 * (3 * K + 2 + J * K + 4 * e)) := by
    calc (C * D ^ d) ^ g = C ^ g * D ^ (d * g) := by ring
      _ ≤ C ^ g * D ^ (g * g) := by gcongr
      _ ≤ C ^ g * ((2 ^ g) ^ (3 * K + 2 + J * K + 4 * e)) ^ (g * g) := by gcongr
      _ = C ^ g * 2 ^ (g ^ 3 * (3 * K + 2 + J * K + 4 * e)) := by ring
  have hJK : J * K ≤ e := by rw [he, mul_comm J]; exact Nat.le_add_right _ _
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : e + g ^ 3 * (J * K + 4 * e) ≤ e * (K + 1) := by
    have h1 : g ^ 3 * (J * K) ≤ g ^ 3 * e := Nat.mul_le_mul_left _ hJK
    subst hK
    have key : ∀ G e J : ℕ, G * (J * (16 * G)) ≤ G * e →
        e + G * (J * (16 * G) + 4 * e) ≤ e * (16 * G + 1) :=
      fun G e J h => by nlinarith [h, Nat.zero_le (G * e)]
    exact key _ _ _ h1
  have h_loc_22377 : prime_level_bound * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * K + 2) * g ^ 3) < 2 ^ e :=
    int_109.trans_le ((he ▸ Nat.le_add_left Z (K * J)).trans Nat.lt_two_pow_self.le)
  calc prime_level_bound * (l ^ (k + b)) ^ g = prime_level_bound * l ^ (b * g) * (l ^ k) ^ g := by ring
    _ ≤ prime_level_bound * l ^ (b * g) * (l * (C * D ^ d)) ^ g := by gcongr
    _ = prime_level_bound * l ^ ((b + 1) * g) * (C * D ^ d) ^ g := by ring
    _ ≤ prime_level_bound * l ^ ((b + 1) * g) * (C ^ g * 2 ^ (g ^ 3 * (3 * K + 2 + J      * K + 4 * e))) := by gcongr
    _ = prime_level_bound * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * K + 2) * g ^ 3) *
        2 ^ (g ^ 3 * (J * K + 4 * e)) := by ring
    _ < 2 ^ e * 2 ^ (g ^ 3 * (J * K + 4 * e)) := Nat.mul_lt_mul_of_pos_right    h_loc_22377 (by positivity)
    _ ≤ 2 ^ (e * (K + 1)) := by rw [← pow_add]; exact Nat.pow_le_pow_right      (by norm_num) parabolic_lie_automorphism_exp_of_nilpotent_ad

private theorem add_two_le_two_pow {g : ℕ} (hg : 2 ≤ g) : g + 2 ≤ 2 ^ g := by
  have h1 : g - 2 < 2 ^ (g - 2) := Nat.lt_two_pow_self
  have h4 : 2 ^ (g - 2) * 2 ^ 2 = 2 ^ g := by rw [← pow_add, Nat.sub_add_cancel hg]
  omega

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  (c : ProjectiveLawRepresentation law V)

theorem power_specialization_endomorphism_relation (exists_weighted_homogeneous_monic_relation : rational_function_extension_degree_bound) {g q : ℕ} (hq : 2 ≤ q) (hrq : r + q ≤ g) (h_loc_11455 : polynomial_law_degree law ≤ g)
    (π : Module.End ℤ V) (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W]
    (s : Module.End ℤ W) (φ : W →+ V) (hφ : ∀ w, φ (s w) = π (φ w)) (height_ratio_le : add_subgroup_condition (⊤ : AddSubgroup W))
    (h_loc_13670 : ∀ w : W, IsOfFinAddOrder w) (hfin : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) {prime_level_bound : ℕ}
    (h_loc_18551 : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ prime_level_bound * m ^ g) (eva_108 : ∃ w, φ w ≠ 0) :
    ∃ C₀ : ℕ, ∀ J : ℕ, 0 < J → ∃ ψ : Polynomial ℤ, ψ ≠ 0 ∧ ψ.natDegree ≤ 16 * g ^ 3 ∧
      (∀ i, |ψ.coeff i| < 2 ^ (16 * g ^ 3 * J + C₀)) ∧
      dim c (⇑(Polynomial.aeval (π ^ J) ψ) '' Set.range φ) < dim c (Set.range φ) := by
  classical
  obtain ⟨C, analytic_geometry, hC⟩ := dimension_drop_of_large_order c exists_weighted_homogeneous_monic_relation φ
  obtain ⟨l, b, w₀, hl, h_loc_14184, -, h_loc_11950⟩ := exists_prime_power_torsion_witness φ h_loc_13670 eva_108
  have hg : 2 ≤ g := by omega
  have hdim : dim c (Set.range φ) ≤ g := by
    have : dim c (Set.range φ) ≤ r + 1 := by unfold dim; exact Nat.findGreatest_le _
    omega
  have hE : polynomial_law_degree law + 2 ≤ 2 ^ g := (Nat.add_le_add_right h_loc_11455 2).trans (add_two_le_two_pow hg)
  have rat_norm_inv_two_le_one : q ≤ 2 ^ g := (show q ≤ g by omega).trans Nat.lt_two_pow_self.le
  refine ⟨prime_level_bound * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * (16 * g ^ 3) + 2) * g ^ 3) + 1, fun J blo_104 => ?_⟩
  set Z := prime_level_bound * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * (16 * g ^ 3) + 2) * g ^ 3) + 1 with int_109
  set K := 16 * g ^ 3 with hK
  set e := K * J + Z with he
  set D := (polynomial_law_degree law + 2) ^ (3 * K + 2) * (q ^ J) ^ K * ((polynomial_law_degree law + 2) ^ 4) ^ e with hD
  have hD0 : 0 < D := by positivity
  set A := C * D ^ dim c (Set.range φ) with hA
  have h_ne_zero_861 : 0 < A := by positivity
  set k := Nat.log l A + 1 with hk
  have h_loc_2316 : A < l ^ k := Nat.lt_pow_succ_log_self hl.one_lt A
  have h_loc_24641 : l ^ k ≤ l * A := by
    rw [hk, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left l (Nat.pow_log_le_self l h_ne_zero_861.ne')
  obtain ⟨w, -, hw⟩ := height_ratio_le (l ^ k) (pow_ne_zero _ hl.ne_zero) w₀ (AddSubgroup.mem_top _)
  let B : AddSubgroup W :=
    { carrier := {x | l ^ (k + b) • x = 0}
      add_mem' := fun {x y} hx hy => by simp_all [smul_add]
      zero_mem' := by simp
      neg_mem' := fun {x} hx => by simp_all [smul_neg] }
  have : Finite B := (hfin _ (pow_ne_zero _ hl.ne_zero)).to_subtype
  have hB : ∀ x ∈ B, (s ^ J) x ∈ B := fun x hx => by
    change l ^ (k + b) • (s ^ J) x = 0
    rw [← map_nsmul, show l ^ (k + b) • x = 0 from hx, map_zero]
  have hwB : w ∈ B := by
    change l ^ (k + b) • w = 0
    rw [pow_add, mul_comm, ← smul_smul, hw, h_loc_14184]
  have hcard : Nat.card B < 2 ^ (e * (K + 1)) := by
    have h1 : Nat.card B ≤ prime_level_bound * (l ^ (k + b)) ^ g := h_loc_18551 _ (pow_ne_zero _ hl.ne_zero)
    exact h1.trans_lt (elimination_degree_bound_of_parameter_eqs hK he (by omega) hE (by omega) rat_norm_inv_two_le_one hdim hD (Nat.lt_succ_self _) h_loc_24641)
  obtain ⟨ψ, h_ne_zero_999, h_loc_10293, h_loc_7902, h_loc_17515⟩ := exists_polynomial_over_adjoin (s ^ J) B hB hwB K e hcard
  refine ⟨ψ, h_ne_zero_999, h_loc_10293, h_loc_7902, ?_⟩
  have exists_mvpolynomial_of_bivariate : degree_bounded_map c ⇑(Polynomial.aeval (π ^ J) ψ) D :=
    degree_bounded_aeval c (Nat.one_le_pow _ _ (by omega)) (π ^ J)
      (fun _ _ h => has_ramification_bound.frobenius_pow_coordinates c hπ J h) K e ψ h_loc_10293 h_loc_7902
  have hcomm : ∀ x, φ ((s ^ J) x) = (π ^ J) (φ x) := fun x => by
    simpa using (aeval_intertwine_1 s π φ hφ (Polynomial.X ^ J) x).symm
  have ht₀ : Polynomial.aeval (π ^ J) ψ (φ w) = 0 := by
    rw [aeval_intertwine_1 (s ^ J) (π ^ J) φ hcomm ψ w, h_loc_17515, map_zero]
  exact hC D (Polynomial.aeval (π ^ J) ψ).toAddMonoidHom hD0 exists_mvpolynomial_of_bivariate (φ w) ⟨w, rfl⟩ ht₀
    (h_loc_2316.trans (h_loc_11950 k w hw))

end Corollaries_1.LogCotangent_1.has_finite_place
