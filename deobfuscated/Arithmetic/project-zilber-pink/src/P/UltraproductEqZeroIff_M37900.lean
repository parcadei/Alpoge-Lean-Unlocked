import P.ExistsColumnChoiceForDetProduct_M05444
import P.ExistsConjugatePreservingSubspace_M58029

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.K
open NumberField Filter Topology Height MvPolynomial

def is_admissible_selector (S : NumberFieldUltrafilterData) : (∀ m, S.k m) →+* S.G where
  toFun := S.exists_congruent_lift_of_small_coordinates
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
theorem selector_eq_iff_eventually_eq {S : NumberFieldUltrafilterData} {x y : ∀ m, S.k m} : is_admissible_selector S x = is_admissible_selector S y ↔ ∀ᶠ m in (S.𝒰 : Filter ℕ), x m = y m :=
  Germ.coe_eq.trans ⟨fun h => h.mono fun _ e => Subtype.ext e, fun h => h.mono fun _ e => congrArg Subtype.val e⟩
theorem ultraproduct_eq_zero_iff_1 {S : NumberFieldUltrafilterData} {x : ∀ m, S.k m} : is_admissible_selector S x = 0 ↔ ∀ᶠ m in (S.𝒰 : Filter ℕ), x m = 0 := selector_eq_iff_eventually_eq (y := 0)
theorem eventually_ne_zero_of_selector_ne_zero {S : NumberFieldUltrafilterData} {x : ∀ m, S.k m} (h : is_admissible_selector S x ≠ 0) : ∀ᶠ m in (S.𝒰 : Filter ℕ), x m ≠ 0 :=
  Ultrafilter.eventually_not.2 fun e => h (ultraproduct_eq_zero_iff_1.2 e)
theorem selector_commutes_with_aeval {S : NumberFieldUltrafilterData} {ι : Type} (x : ι → ∀ m, S.k m) (f : MvPolynomial ι ℤ) :
    is_admissible_selector S (fun m => aeval (x · m) f) = aeval (fun l => is_admissible_selector S (x l)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact map_intCast (is_admissible_selector S) a
  | add p q hp hq =>
    simp only [map_add]
    rw [← hp, ← hq]; rfl
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    rw [← hp]; rfl

theorem absolute_value_bound_of_adjoin (h0 : integral_differential_tensor_lattice) (finite_type_of_open_fiber_point : rat_adjoin_element) : polynomial_atlas_arithmetic_condition := by
  intro S k₀ ν β _ _ κ _ ρ a n ξ δ h_loc_4391 x e reduction_of_canonical_height_hypotheses w pairing_eq_zero_of_weight_sum_ne_zero_1 hO total_degree_aeval_le_sq hδ hW wei_121 hl ε ε0
  classical
  have : CharZero S.G := charZero_of_injective_ringHom
    ((Germ.coeRingHom (S.𝒰 : Filter ℕ)).comp (Pi.constRingHom ℕ ℂ)).injective
  obtain ⟨r, I, c, arithmetic_analytic_parametrization_base_change, hi, ha⟩ := lifted_constraint_subspace k₀ _ total_degree_aeval_le_sq
  choose y mixed_anticommutator_eq_scaled_delta y2 using fun i => pairing_eq_zero_of_weight_sum_ne_zero_1 (arithmetic_analytic_parametrization_base_change i)
  let X : (Fin ρ ⊕ Fin r) ⊕ ν → ∀ m, S.k m := Sum.elim (Sum.elim (ξ ∘ I) y) ξ
  have residue_coordinate_1 : (fun l => is_admissible_selector S (X l)) ∘ Sum.inl = Sum.elim ((fun j => S.exists_congruent_lift_of_small_coordinates (ξ j)) ∘ I) c :=
    funext (Sum.rec (fun _ => rfl) fun i => (mixed_anticommutator_eq_scaled_delta i).symm)
  rw [← residue_coordinate_1] at hi ha
  obtain ⟨P, hP⟩ := eqns (fun l => is_admissible_selector S (X l)) hi ha
  obtain ⟨C₀, C0, hC⟩ : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ m in (S.𝒰 : Filter ℕ), ∑ l, S.ht (X l) m ≤ C₀ := by
    have b : ∀ j, ∃ C, ∀ᶠ m in (S.𝒰 : Filter ℕ), S.ht (ξ j) m ≤ C := fun j => by
      obtain ⟨z, C, e, h⟩ := hO j
      exact ⟨C, by filter_upwards [selector_eq_iff_eventually_eq.1 e, h] with m e h; simpa only [NumberFieldUltrafilterData.ht, e] using h⟩
    have : ∀ l, ∃ C, ∀ᶠ m in (S.𝒰 : Filter ℕ), S.ht (X l) m ≤ C :=
      Sum.rec (Sum.rec (fun l => b (I l)) fun i => ⟨1, (y2 i).eventually (eventually_le_nhds one_pos)⟩) b
    choose C hC using this
    exact ⟨|∑ l, C l| + 1, by positivity, (eventually_all.2 hC).mono fun m h =>
      (Finset.sum_le_sum fun l _ => h l).trans ((le_abs_self _).trans (by linarith))⟩
  obtain ⟨η, eta_pos, hη⟩ : ∃ η : ℝ, 0 < η ∧ (a + 1) * (η * C₀) = ε / 2 := ⟨ε / 2 / (a + 1) / C₀, by positivity, by field_simp⟩
  obtain ⟨𝓗, C, fin, z0, finite_type_of_open_fiber_point⟩ := finite_type_of_open_fiber_point _ _ P η eta_pos
  have lim := (((S.exi_138.const_mul C).add (wei_121.add ((tendsto_finsetSum Finset.univ fun i _ => y2 i).const_mul 2))).const_mul
    (a : ℝ)).add (small S (a * (ρ + r) + n))
  simp only [mul_zero, add_zero, Finset.sum_const_zero] at lim
  have ch : ∀ i j, ∀ᶠ m in (S.𝒰 : Filter ℕ), ∑ l, h_loc_4391 i (I l) m * aeval (X · m) (pderiv (.inl (.inl l)) (P j)) +
      h_loc_4391 i j m * aeval (X · m) (pderiv (.inr j) (P j)) = 0 := fun i j => by
    have h := value_direct_sum_ge_log_card (δ i) (fun l => is_admissible_selector S (X l)) (P j)
    have k : ∀ l, δ i (is_admissible_selector S (X (.inl (.inr l)))) = 0 := fun l =>
      (congrArg (δ i) (mixed_anticommutator_eq_scaled_delta l).symm).trans ((δ i).map_algebraMap ⟨_, arithmetic_analytic_parametrization_base_change l⟩)
    have shifted_commutator_sandwich_eq_zero : ∀ l, δ i (is_admissible_selector S (X (.inl (.inl l)))) = is_admissible_selector S (h_loc_4391 i (I l)) := fun l => hδ i (I l)
    have mul_106 : δ i (is_admissible_selector S (X (.inr j))) = is_admissible_selector S (h_loc_4391 i j) := hδ i j
    rw [(hP j).1, map_zero, Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.sum_eq_single j
      (fun l _ hl => by rw [(hP j).2.2 l hl, map_zero, mul_zero]) (by simp)] at h
    simp only [k, shifted_commutator_sandwich_eq_zero, mul_106, zero_mul, Finset.sum_const_zero, add_zero, ← selector_commutes_with_aeval, ← map_mul, ← map_sum, ← map_add] at h
    exact (ultraproduct_eq_zero_iff_1.1 h.symm).mono fun m hm => by simpa using hm
  have exponential_growth_index : ∀ H ∈ 𝓗, ∀ᶠ m in (S.𝒰 : Filter ℕ), aeval (fun l => X (.inl l) m) H ≠ 0 := fun H hH =>
    eventually_ne_zero_of_selector_ne_zero (x := fun m => aeval (fun l => X (.inl l) m) H) (by
      rw [selector_commutes_with_aeval (fun l => X (.inl l)) H]
      exact (SiegelGeometry.scalar_extension_condition_1.fraction_field_image_of_independent hi).eval_ne_zero_iff_eventually (by rintro rfl; exact z0 hH))
  filter_upwards [hl, hC, lim.eventually (eventually_le_nhds (half_pos ε0)), eventually_all.2 fun i => eventually_all.2 (ch i),
    (eventually_all_finite fin).2 exponential_growth_index, eventually_all.2 fun j => ultraproduct_eq_zero_iff_1.1 ((selector_commutes_with_aeval X (P j)).trans (hP j).1),
    eventually_all.2 fun j => eventually_ne_zero_of_selector_ne_zero ((selector_commutes_with_aeval X _).trans_ne (hP j).2.1)] with m ⟨x0, hl⟩ hC lim ch exponential_growth_index p0 p1
  have := S.exists_extension_matrix_data m
  let V : Fin ρ ⊕ Fin r → (Fin ρ ⊕ Fin r) ⊕ ν → S.k m := fun s => Sum.elim (fun t => if s = t then 1 else 0) fun j =>
    -aeval (X · m) (pderiv (.inl s) (P j)) / aeval (X · m) (pderiv (.inr j) (P j))
  obtain ⟨A, B, A1, vector_submodule_of_matrix, g⟩ := matrix_specialization_of_nonzero_coord (X · m) V (fun _ _ => rfl) (fun i j => h_loc_4391 i j m) (Matrix.of fun i l => h_loc_4391 i (I l) m)
    (fun i j => by
      simp only [V, Sum.elim_inr, Matrix.of_apply, ← mul_div_assoc, ← Finset.sum_div, mul_neg, Finset.sum_neg_distrib]
      exact eq_div_of_mul_eq (p1 j) (eq_neg_of_add_eq_zero_right (ch i j))) (x m) e a n (hW m) x0 hl
  have q := (finite_type_of_open_fiber_point (S.k m) (X · m) V ⟨p0, by
    rw [show (Matrix.of fun i j => aeval (X · m) (pderiv (.inr j) (P i))) =
      Matrix.diagonal fun j => aeval (X · m) (pderiv (.inr j) (P j)) from Matrix.ext fun i j => by
        by_cases h : i = j
        · rw [h, Matrix.diagonal_apply_eq, Matrix.of_apply]
        · rw [Matrix.diagonal_apply_ne _ h, Matrix.of_apply, (hP i).2.2 j (Ne.symm h), map_zero], Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun j _ => p1 j, fun _ _ => rfl, fun s j => by
      rw [Fintype.sum_sum_type, Finset.sum_eq_single j (fun l _ hl => by rw [(hP j).2.2 l hl, map_zero, mul_zero])
        (by simp)]
      simp only [V, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [div_mul_cancel₀ _ (p1 j), add_neg_cancel]⟩).resolve_left (fun ⟨H, a, b⟩ => exponential_growth_index H a b) A B A1 vector_submodule_of_matrix
  have d0 : (0 : ℝ) < Module.finrank ℚ (S.k m) := one_pos.trans_le (number_field_finrank_pos S m)
  have h1 := S.pos m
  have f670928 : ∀ b, complex_vector_height (fun i => (x m b i : ℂ)) = logHeight (x m b) / Module.finrank ℚ (S.k m) := fun b =>
    ((h0.1 _ _).1 _ ⟨S.k m, this, x m b, 1, one_ne_zero, x0 b, fun i => (one_mul _).symm,
      (div_mul_cancel₀ _ d0.ne').symm⟩).1
  simp only [f670928, ← mul_div_assoc, ← Finset.sum_div]
  simp only [NumberFieldUltrafilterData.ht, ← Finset.sum_div] at hC lim
  change _ ≤ a * (_ + _ + 2 * ∑ c, logHeight₁ (y c m)) + _ at g
  change _ ≤ _ + _ * (C * (field_height_constant (S.k m) + _)) at q
  rw [div_le_iff₀ h1, div_le_iff₀ d0] at hC
  rw [div_le_iff₀ d0]
  generalize (Module.finrank ℚ (S.k m) : ℝ) = d at *
  have exists_square_decomposition_of_quartic : a * (d * (C * (field_height_constant (S.k m) + d)) + w m * d + 2 * ∑ c, logHeight₁ (y c m)) + (a * (ρ + r) + n) * d ≤
      ε / 2 * (S.h m * d) := le_of_eq_of_le (by field_simp; ring) (mul_le_mul_of_nonneg_right lim (mul_pos h1 d0).le)
  have exi_119 := mul_le_mul_of_nonneg_left (q.trans (add_le_add_left (mul_le_mul_of_nonneg_left hC eta_pos.le) _))
    (Nat.cast_nonneg (α := ℝ) a)
  have exists_affine_fourth_power_repr : 0 ≤ η * C₀ * (S.h m * d) := by positivity
  have count_le_succ_height_mul_pi := congrArg (· * (S.h m * d)) hη
  beta_reduce at count_le_succ_height_mul_pi
  linarith

end is_admissible_matrix.galois_equivariant_correspondence_growth.K
