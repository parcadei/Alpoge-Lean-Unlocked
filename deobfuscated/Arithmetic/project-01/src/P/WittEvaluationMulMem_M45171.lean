import P.WittPowerTerm_M08226

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private lemma witt_submodule_add_le (hS : SeparatingFormFamily.polynomial_elimination_condition_70) (a b : ℝ) :
    witt_evaluation_submodule p K n x a * witt_evaluation_submodule p K n x b ≤ witt_evaluation_submodule p K n x (a + b) :=
  Submodule.mul_le.mpr fun _ hy _ hz => (hS p K n η S x).2.2.1 a b _ _ hy hz

private lemma witt_evaluation_mul_mem (hS : SeparatingFormFamily.polynomial_elimination_condition_70) {T : Submodule K S} {y z : S} {a b d : ℝ}
    (hy : y ∈ T * witt_evaluation_submodule p K n x a) (hz : z ∈ witt_evaluation_submodule p K n x b) (hd : a + b ≤ d) :
    y * z ∈ T * witt_evaluation_submodule p K n x d := by
  have h := Submodule.mul_mem_mul hy hz
  rw [mul_assoc] at h
  exact mul_le_mul_right ((witt_submodule_add_le hS a b).trans ((hS p K n η S x).1 hd)) T h
end Lemmas

private lemma power_add_power_le_tenth {X a b : ℕ} (hX : 2 ≤ X) (ha : a ≤ 9) (hb : b ≤ 9) :
    X ^ a + X ^ b ≤ X ^ 10 := by
  have h0 : 0 < X := by omega
  have h1 := Nat.pow_le_pow_right h0 ha
  have h2 := Nat.pow_le_pow_right h0 hb
  have h3 : 2 * X ^ 9 ≤ X ^ 10 := by
    rw [pow_succ X 9, mul_comm (X ^ 9) X]
    exact Nat.mul_le_mul_right _ hX
  omega

theorem prime_matrix_condition_of_elimination : SeparatingFormFamily.polynomial_elimination_condition_70 → witt_matrix_entry_filtration_bounds → polynomial_weight_condition_4 →
    polynomial_degree_condition_93 → polynomial_homogeneity_condition := by
  intro hS h_loc_8922 hBe h_loc_3358 p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u y v w 𝔅 I hΓ hk hQ h_mem_1883 hδ
    ht hx wed_100 hu hxs uniform_points_of_torsion_orbit_sum h_le_2504 hI
  obtain ⟨u₁, hu₁, -⟩ := hu.2
  have h_loc_4613 : witt_matrix_lift p m Γ θ D k c ε N δ Q e x u' t u y v w :=
    ⟨hΓ, hk, hQ, h_mem_1883, hδ, ht, hx, wed_100, hu, hxs, uniform_points_of_torsion_orbit_sum⟩
  obtain ⟨M, hsum, hidx, hw, h_loc_15676⟩ := h_loc_8922 p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w h_loc_4613 hu₁
  have hei_109 := hBe p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w 𝔅 h_loc_4613 hu₁ h_le_2504
  have h_loc_20120 := h_loc_3358 p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w 𝔅 h_loc_4613 hu₁ hei_109
  have hδ1 : δ ≤ 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have h_loc_15795 : N + δ ≤ k + 1 := by omega
  have h_mem_156 : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
  have h_loc_6197 : ((c + k + 2) ^ 5 : ℕ) + ((c + k + 2) ^ 5 : ℕ) ≤ ((c + k + 2) ^ 10 : ℕ) :=
    power_add_power_le_tenth (by omega) (by norm_num) (by norm_num)
  have h_loc_16206 : ((c + k + 2) ^ 6 : ℕ) + ((c + k + 2) ^ 5 : ℕ) ≤ ((c + k + 2) ^ 10 : ℕ) :=
    power_add_power_le_tenth (by omega) (by norm_num) (by norm_num)
  have h_le_6741 : ((k + 2) ^ 5 : ℕ) + ((k + 2) ^ 5 : ℕ) ≤ ((k + 2) ^ 10 : ℕ) :=
    power_add_power_le_tenth (by omega) (by norm_num) (by norm_num)
  rw [hsum I hI, Finset.mul_sum]
  refine Submodule.sum_mem _ fun J _ => ?_
  by_cases hM : M J I = 0
  · simp [hM]
  have hJI := hidx J I hM
  by_cases blo_104 : index p m Γ J < θ * p ^ m
  · apply Submodule.mem_sup_right
    have h1 := hei_109 J blo_104
    have h2 := hw J I (N + δ) h_loc_15795
    rw [mul_left_comm]
    exact witt_evaluation_mul_mem hS h1 h2 (by exact_mod_cast h_loc_6197)
  · push_neg at blo_104
    have h1 := h_loc_20120 J (lt_of_le_of_lt hJI hI)
    have h2 := h_loc_15676 J I (by omega)
    have h3 := hw J I δ (by omega)
    have hsplit : u.coeff 0 ^ ((N + δ) * p ^ m) *
        ((witt_lift_polynomial p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) =
        (u.coeff 0 ^ (N * p ^ m) * (witt_lift_polynomial p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J) *
          (u.coeff 0 ^ (δ * p ^ m) * M J I) := by
      rw [add_mul, pow_add]; ring
    rw [hsplit]
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
    rw [← hab, add_mul]
    exact Submodule.add_mem_sup (witt_evaluation_mul_mem hS ha h2 (by exact_mod_cast h_le_6741))
      (witt_evaluation_mul_mem hS hb h3 (by exact_mod_cast h_loc_16206))

end w_arith.FixedDegree_1
