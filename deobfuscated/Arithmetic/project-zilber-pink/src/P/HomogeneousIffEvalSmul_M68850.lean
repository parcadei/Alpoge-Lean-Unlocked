import Mathlib
import P.AffineRelationSystem_M94191

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring

open valuation_polynomial_data_1 (CompatibleLevelOperators Alg_100 SurjectiveParabolicLieEndomorphism)

section h_arg_1278
variable {T : CompatibleLevelOperators}

theorem homogeneous_iff_eval_smul {j : ℕ} {f : T.R} : T.ideal_tuple_condition j f ↔ ∀ (s : ℂˣ) x, T.ev (s • x) f = s.1 ^ j * T.ev x f := Iff.rfl

theorem ideal_tuple_zero_3 (j : ℕ) : T.ideal_tuple_condition j 0 := homogeneous_iff_eval_smul.2 fun s x => by simp

theorem ideal_tuple_one_1 : T.ideal_tuple_condition 0 1 := homogeneous_iff_eval_smul.2 fun s x => by simp

theorem ideal_tuple_algebraic_constant (q : Alg_100) : T.ideal_tuple_condition 0 (algebraMap Alg_100 T.R q) := homogeneous_iff_eval_smul.2 fun s x => by simp

theorem ideal_tuple_condition_mul_3 {i j : ℕ} {f g : T.R} (hf : T.ideal_tuple_condition i f) (hg : T.ideal_tuple_condition j g) : T.ideal_tuple_condition (i + j) (f * g) :=
  homogeneous_iff_eval_smul.2 fun s x => by rw [map_mul, map_mul, homogeneous_iff_eval_smul.1 hf s x, homogeneous_iff_eval_smul.1 hg s x, pow_add]; ring

theorem ideal_tuple_add {j : ℕ} {f g : T.R} (hf : T.ideal_tuple_condition j f) (hg : T.ideal_tuple_condition j g) : T.ideal_tuple_condition j (f + g) :=
  homogeneous_iff_eval_smul.2 fun s x => by rw [map_add, map_add, homogeneous_iff_eval_smul.1 hf s x, homogeneous_iff_eval_smul.1 hg s x]; ring

theorem ideal_tuple_neg {j : ℕ} {f : T.R} (hf : T.ideal_tuple_condition j f) : T.ideal_tuple_condition j (-f) :=
  homogeneous_iff_eval_smul.2 fun s x => by rw [map_neg, map_neg, homogeneous_iff_eval_smul.1 hf s x]; ring

theorem homogeneous_pow {j : ℕ} {f : T.R} (hf : T.ideal_tuple_condition j f) (n : ℕ) : T.ideal_tuple_condition (j * n) (f ^ n) := by
  induction n with
  | zero => simpa using (ideal_tuple_one_1 (T := T))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ideal_tuple_condition_mul_3 ih hf

theorem eq_zero_of_evaluations_zero {f : T.R} (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn Alg_100 id ({f} : Set T.R) := (linearIndepOn_singleton_iff Alg_100).2 hf
  have h3 := (linearIndepOn_singleton_iff ℂ).1 (T.ind _ h1)
  exact h3 (funext h)

theorem coeff_eq_of_sum_eq_monomial (N l : ℕ) (c : ℕ → ℂ) (A : ℂ)
    (h : ∀ s : ℂ, s ≠ 0 → ∑ i ∈ Finset.range N, s ^ i * c i = s ^ l * A) :
    (∀ i ∈ Finset.range N, c i = if i = l then A else 0) ∧ (l ∉ Finset.range N → A = 0) := by
  have hp0 : (∑ i ∈ Finset.range N, Polynomial.C (c i) * Polynomial.X ^ i - Polynomial.C A * Polynomial.X ^ l) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := ({0}ᶜ : Set ℂ))
    · intro s hs
      show Polynomial.eval s _ = 0
      simp only [Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [sub_eq_zero]
      calc ∑ i ∈ Finset.range N, c i * s ^ i = ∑ i ∈ Finset.range N, s ^ i * c i :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = s ^ l * A := h s hs
        _ = A * s ^ l := mul_comm _ _
    · exact (Set.finite_singleton (0 : ℂ)).infinite_compl
  have hc : ∀ n, (if n ∈ Finset.range N then c n else 0) - (if n = l then A else 0) = 0 := by
    intro n
    have := congrArg (fun q => Polynomial.coeff q n) hp0
    simp only [Polynomial.coeff_sub, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_ite_eq] at this
    exact this
  refine ⟨fun i hi => ?_, fun hl => ?_⟩
  · have := hc i
    rw [if_pos hi] at this
    exact sub_eq_zero.1 this
  · have := hc l
    rw [if_neg hl, if_pos rfl, zero_sub, neg_eq_zero] at this
    exact this

theorem homogeneous_components_unique {N j : ℕ} {f : T.R} {g : ℕ → T.R} (hf : T.ideal_tuple_condition j f) (hg : ∀ i, T.ideal_tuple_condition i (g i))
    (h : f = ∑ i ∈ Finset.range N, g i) :
    (∀ i ∈ Finset.range N, g i = if i = j then f else 0) ∧ (j ∉ Finset.range N → f = 0) := by
  have key : ∀ x, (∀ i ∈ Finset.range N, T.ev x (g i) = if i = j then T.ev x f else 0) ∧
      (j ∉ Finset.range N → T.ev x f = 0) := by
    intro x
    apply coeff_eq_of_sum_eq_monomial N j (fun i => T.ev x (g i)) (T.ev x f)
    intro s hs
    have e := homogeneous_iff_eval_smul.1 hf (Units.mk0 s hs) x
    rw [Units.val_mk0] at e
    calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (g i)
        = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (g i) := Finset.sum_congr rfl fun i _ => by
          rw [homogeneous_iff_eval_smul.1 (hg i) (Units.mk0 s hs) x, Units.val_mk0]
      _ = T.ev (Units.mk0 s hs • x) f := by rw [h, map_sum]
      _ = s ^ j * T.ev x f := e
  refine ⟨fun i hi => ?_, fun hj => eq_zero_of_evaluations_zero fun x => (key x).2 hj⟩
  by_cases hij : i = j
  · rw [if_pos hij]
    apply sub_eq_zero.1
    apply eq_zero_of_evaluations_zero; intro x
    rw [map_sub, (key x).1 i hi, if_pos hij, sub_self]
  · rw [if_neg hij]
    apply eq_zero_of_evaluations_zero; intro x
    rw [(key x).1 i hi, if_neg hij]

theorem homogeneous_of_mul_right {j l : ℕ} {a g : T.R} (hg0 : g ≠ 0) (hg : T.ideal_tuple_condition j g) (h_le_4758 : T.ideal_tuple_condition (l + j) (a * g)) : T.ideal_tuple_condition l a := by
  obtain ⟨N, c, hc, ha⟩ := T.transfer_invariant_valuation_predicate a
  have house_zero_2 : ∀ i ∈ Finset.range N, i ≠ l → c i = 0 := by
    intro i hi intermediate_valuation_condition_holds_2
    have hm : c i * g = 0 := by
      apply eq_zero_of_evaluations_zero; intro x
      rw [map_mul]
      by_cases hgx : T.ev x g = 0
      · rw [hgx, mul_zero]
      · have hp := (coeff_eq_of_sum_eq_monomial N l (fun i => T.ev x (c i)) (T.ev x a) ?_).1 i hi
        · have hp' : T.ev x (c i) = if i = l then T.ev x a else 0 := hp
          rw [hp', if_neg intermediate_valuation_condition_holds_2, zero_mul]
        · intro s hs
          have e1 := homogeneous_iff_eval_smul.1 h_le_4758 (Units.mk0 s hs) x
          have e2 := homogeneous_iff_eval_smul.1 hg (Units.mk0 s hs) x
          rw [Units.val_mk0] at e1 e2
          have spe_100 : T.ev (Units.mk0 s hs • x) a = s ^ l * T.ev x a := by
            rw [map_mul, e2, map_mul, pow_add] at e1
            have hsj : s ^ j * T.ev x g ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) hgx
            apply mul_right_cancel₀ hsj
            rw [e1]; ring
          calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (c i)
              = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (c i) := Finset.sum_congr rfl fun i _ => by
                rw [homogeneous_iff_eval_smul.1 (hc i) (Units.mk0 s hs) x, Units.val_mk0]
            _ = T.ev (Units.mk0 s hs • x) a := by rw [← map_sum, ← ha]
            _ = s ^ l * T.ev x a := spe_100
    exact (mul_eq_zero.1 hm).resolve_right hg0
  by_cases hl : l ∈ Finset.range N
  · rw [ha, Finset.sum_eq_single_of_mem l hl (fun i hi intermediate_valuation_condition_holds_2 => house_zero_2 i hi intermediate_valuation_condition_holds_2)]
    exact hc l
  · rw [ha, Finset.sum_eq_zero (fun i hi => house_zero_2 i hi (fun h => hl (h ▸ hi)))]
    exact ideal_tuple_zero_3 l

theorem fixed_mul_mem {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.exists_base_coordinates_of_galois_stable_line A) (hg : g ∈ T.exists_base_coordinates_of_galois_stable_line A) : f * g ∈ T.exists_base_coordinates_of_galois_stable_line A :=
  fun γ hγ => by rw [map_mul, hf γ hγ, hg γ hγ]
theorem add_mem_fixed_ring {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.exists_base_coordinates_of_galois_stable_line A) (hg : g ∈ T.exists_base_coordinates_of_galois_stable_line A) : f + g ∈ T.exists_base_coordinates_of_galois_stable_line A :=
  fun γ hγ => by rw [map_add, hf γ hγ, hg γ hγ]
theorem neg_mem_fixed_ring_1 {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.exists_base_coordinates_of_galois_stable_line A) : -f ∈ T.exists_base_coordinates_of_galois_stable_line A :=
  fun γ hγ => by rw [map_neg, hf γ hγ]
theorem one_mem_fixed {A : Subgroup T.G} : (1 : T.R) ∈ T.exists_base_coordinates_of_galois_stable_line A := fun γ _ => map_one _
theorem zero_mem_fixed_ring_1 {A : Subgroup T.G} : (0 : T.R) ∈ T.exists_base_coordinates_of_galois_stable_line A := fun γ _ => map_zero _
theorem fixed_subring_pow_mem {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.exists_base_coordinates_of_galois_stable_line A) (n : ℕ) : f ^ n ∈ T.exists_base_coordinates_of_galois_stable_line A :=
  fun γ hγ => by rw [map_pow, hf γ hγ]
theorem mem_bottom_filtration (f : T.R) : f ∈ T.exists_base_coordinates_of_galois_stable_line ⊥ := fun γ hγ => by
  rw [Subgroup.mem_bot.1 hγ, map_one, AlgEquiv.one_apply]

variable {A : Subgroup T.G} {x : T.X}

theorem val_unique_2 {a : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x a c') : c = c' := by
  obtain ⟨j, f, -, g, -, -, -, hg, ha, hc⟩ := h
  obtain ⟨j', f', -, g', -, -, -, hg', ha', hc'⟩ := h'
  have e : f * g' = f' * g := IsFractionRing.injective T.R T.Ω (by rw [map_mul, map_mul, ← ha, ← ha']; ring)
  have e2 := congrArg (T.ev x) e
  rw [map_mul, map_mul, ← hc, ← hc'] at e2
  have : (c - c') * (T.ev x g * T.ev x g') = 0 := by linear_combination e2
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hg hg')

theorem val_add_1 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a + b) (c + c') := by
  obtain ⟨j, f, hf, g, hg, transformed_vector_eigenvalue, con_105, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', h_diff_50, h_le_2147, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * g' + f' * g, add_mem_fixed_ring (fixed_mul_mem hf hg') (fixed_mul_mem hf' hg), g * g', fixed_mul_mem hg hg',
    ideal_tuple_add (ideal_tuple_condition_mul_3 transformed_vector_eigenvalue h_le_2147) (by rw [add_comm]; exact ideal_tuple_condition_mul_3 h_diff_50 con_105), ideal_tuple_condition_mul_3 con_105 h_le_2147,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_add, map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_add, map_mul]; rw [← hc, ← hc']; ring

theorem val_mul_1 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a * b) (c * c') := by
  obtain ⟨j, f, hf, g, hg, transformed_vector_eigenvalue, con_105, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', h_diff_50, h_le_2147, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * f', fixed_mul_mem hf hf', g * g', fixed_mul_mem hg hg', ideal_tuple_condition_mul_3 transformed_vector_eigenvalue h_diff_50, ideal_tuple_condition_mul_3 con_105 h_le_2147,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_mul]; rw [← hc, ← hc']; ring

theorem val_neg_2 {a : T.F} {c : ℂ} (h : Val A x a c) : Val A x (-a) (-c) := by
  obtain ⟨j, f, hf, g, hg, transformed_vector_eigenvalue, con_105, hx, ha, hc⟩ := h
  refine ⟨j, -f, neg_mem_fixed_ring_1 hf, g, hg, ideal_tuple_neg transformed_vector_eigenvalue, con_105, hx, ?_, ?_⟩
  · simp only [map_neg]; rw [← ha]; ring
  · simp only [map_neg]; rw [← hc]; ring

theorem val_zero_1 : Val A x (0 : T.F) 0 :=
  ⟨0, 0, zero_mem_fixed_ring_1, 1, one_mem_fixed, ideal_tuple_zero_3 0, ideal_tuple_one_1, by simp, by simp, by simp⟩

theorem val_one_1 : Val A x (1 : T.F) 1 :=
  ⟨0, 1, one_mem_fixed, 1, one_mem_fixed, ideal_tuple_one_1, ideal_tuple_one_1, by simp, by simp, by simp⟩

theorem val_inv_3 {a : T.F} {c : ℂ} (h : Val A x a c) (hc0 : c ≠ 0) : Val A x a⁻¹ c⁻¹ := by
  obtain ⟨j, f, hf, g, hg, transformed_vector_eigenvalue, con_105, hx, ha, hc⟩ := h
  have hfx : T.ev x f ≠ 0 := by rw [← hc]; exact mul_ne_zero hc0 hx
  have eq_zero_of_rat_mul_integral : T.ι f ≠ 0 := by
    intro h0; apply hfx
    rw [(IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm)), map_zero]
  have hφ : T.φ a ≠ 0 := by intro h0; apply eq_zero_of_rat_mul_integral; rw [← ha, h0, zero_mul]
  refine ⟨j, g, hg, f, hf, con_105, transformed_vector_eigenvalue, hfx, ?_, ?_⟩
  · rw [map_inv₀, ← ha]; field_simp
  · rw [← hc]; field_simp

end h_arg_1278

def orbit_subring (T : CompatibleLevelOperators) (A : Subgroup T.G) (x : T.X) : Subring T.F where
  carrier := {a | ∃ c, Val A x a c}
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, val_mul_1 h h'⟩
  one_mem' := ⟨1, val_one_1⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, val_add_1 h h'⟩
  zero_mem' := ⟨0, val_zero_1⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, val_neg_2 h⟩

theorem mem_orbit_subring_iff {T : CompatibleLevelOperators} {A : Subgroup T.G} {x : T.X} {a : T.F} : a ∈ orbit_subring T A x ↔ ∃ c, Val A x a c := Iff.rfl

def orbit_evaluation (T : CompatibleLevelOperators) (A : Subgroup T.G) (x : T.X) : orbit_subring T A x →+* ℂ where
  toFun a := Classical.choose a.2
  map_one' := val_unique_2 (Classical.choose_spec (orbit_subring T A x).one_mem) val_one_1
  map_mul' a b := val_unique_2 (Classical.choose_spec (a * b).2) (val_mul_1 (Classical.choose_spec a.2) (Classical.choose_spec b.2))
  map_zero' := val_unique_2 (Classical.choose_spec (orbit_subring T A x).zero_mem) val_zero_1
  map_add' a b := val_unique_2 (Classical.choose_spec (a + b).2) (val_add_1 (Classical.choose_spec a.2) (Classical.choose_spec b.2))

theorem orbit_element_has_value {T : CompatibleLevelOperators} {A : Subgroup T.G} {x : T.X} (a : orbit_subring T A x) : Val A x a.1 (orbit_evaluation T A x a) :=
  Classical.choose_spec a.2

theorem exists_evaluation_subring (T : CompatibleLevelOperators) (A : Subgroup T.G) (x : T.X) : ∃ (L : Subring T.F) (ε : L →+* ℂ),
    (∀ a c, Val A x a c ↔ ∃ h : a ∈ L, ε ⟨a, h⟩ = c) ∧ ∀ a : L, ε a ≠ 0 → a.1⁻¹ ∈ L := by
  refine ⟨orbit_subring T A x, orbit_evaluation T A x, fun a c => ⟨fun h => ⟨⟨c, h⟩, val_unique_2 (orbit_element_has_value ⟨a, ⟨c, h⟩⟩) h⟩, ?_⟩, ?_⟩
  · rintro ⟨ha, rfl⟩; exact orbit_element_has_value ⟨a, ha⟩
  · intro a ha; exact ⟨_, val_inv_3 (orbit_element_has_value a) ha⟩

def lift_through_field_map {S : Type} [Ring S] (T : CompatibleLevelOperators) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) : T.F :=
  Classical.choose (RingHom.mem_range.1 (h s))

theorem map_chosen_preimage_1 {S : Type} [Ring S] (T : CompatibleLevelOperators) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (lift_through_field_map T Ψ h s) = Ψ s := Classical.choose_spec (RingHom.mem_range.1 (h s))

def lift_ring_hom_of_range_1 {S : Type} [Ring S] (T : CompatibleLevelOperators) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) : S →+* T.F where
  toFun := lift_through_field_map T Ψ h
  map_one' := T.φ.injective (by rw [map_chosen_preimage_1, map_one, map_one])
  map_mul' a b := T.φ.injective (by rw [map_chosen_preimage_1, map_mul, map_mul, map_chosen_preimage_1, map_chosen_preimage_1])
  map_zero' := T.φ.injective (by rw [map_chosen_preimage_1, map_zero, map_zero])
  map_add' a b := T.φ.injective (by rw [map_chosen_preimage_1, map_add, map_add, map_chosen_preimage_1, map_chosen_preimage_1])

theorem map_lift_through_field_map {S : Type} [Ring S] (T : CompatibleLevelOperators) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (lift_ring_hom_of_range_1 T Ψ h s) = Ψ s := map_chosen_preimage_1 T Ψ h s

section h_arg_5198
variable {T : CompatibleLevelOperators}

def level_action_equiv (T : CompatibleLevelOperators) (g : T.G) : T.Ω ≃+* T.Ω := T.ext (T.ρ g).toRingEquiv

theorem induced_action_embedding (g : T.G) (r : T.R) : level_action_equiv T g (T.ι r) = T.ι (T.ρ g r) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ r

theorem action_apply_inverse (g : T.G) (r : T.R) : T.ρ g (T.ρ g⁻¹ r) = r := by
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

theorem ambient_action_inv_cancel (g : T.G) (y : T.Ω) : level_action_equiv T g (level_action_equiv T g⁻¹ y) = y := by
  have : ((level_action_equiv T g).toRingHom.comp (level_action_equiv T g⁻¹).toRingHom) = RingHom.id T.Ω := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors T.R)
    ext r
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingHom.id_apply]
    rw [induced_action_embedding, induced_action_embedding, action_apply_inverse]
  exact congrArg (fun ψ => ψ y) this

theorem eval_action_1 (g : T.G) (f : T.R) (x : T.X) : T.ev x (T.ρ g f) = T.ev (g⁻¹ • x) f := by
  have := T.eval_smul_transform g f (g⁻¹ • x)
  rwa [smul_inv_smul] at this

theorem ideal_tuple_action {j : ℕ} {f : T.R} (g : T.G) (hf : T.ideal_tuple_condition j f) : T.ideal_tuple_condition j (T.ρ g f) :=
  homogeneous_iff_eval_smul.2 fun s x => by rw [eval_action_1, eval_action_1, T.adjoint_commutator_estimate, homogeneous_iff_eval_smul.1 hf]

theorem action_map_mem_range (g : T.G) (a : T.F) : level_action_equiv T g (T.φ a) ∈ T.φ.range := by
  obtain ⟨j, f, h, hf, hh, ha⟩ := (T.mem_range_iff_exists_quotient (T.φ a)).1 (RingHom.mem_range_self _ _)
  refine (T.mem_range_iff_exists_quotient _).2 ⟨j, T.ρ g f, T.ρ g h, ideal_tuple_action g hf, ideal_tuple_action g hh, ?_⟩
  rw [ha, map_div₀, induced_action_embedding, induced_action_embedding]

def left_field_action (T : CompatibleLevelOperators) (g : T.G) : T.F →+* T.F :=
  lift_ring_hom_of_range_1 T ((level_action_equiv T g).toRingHom.comp T.φ) (fun a => action_map_mem_range g a)

theorem embedding_equivariant (g : T.G) (a : T.F) : T.φ (left_field_action T g a) = level_action_equiv T g (T.φ a) :=
  map_lift_through_field_map T _ _ a

theorem exists_valuation_preserving_realization (T : CompatibleLevelOperators) : ∀ g : T.G, ∃ π, Int_100 g π ∧ ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c := by
  intro g
  refine ⟨left_field_action T g⁻¹, fun a => embedding_equivariant g⁻¹ a, fun x a c => ⟨?_, ?_⟩⟩
  · rintro ⟨j, f, -, h, -, transformed_vector_eigenvalue, h_diff_78, hx, ha, hc⟩
    refine ⟨j, T.ρ g f, mem_bottom_filtration _, T.ρ g h, mem_bottom_filtration _, ideal_tuple_action g transformed_vector_eigenvalue, ideal_tuple_action g h_diff_78,
      by rwa [T.eval_smul_transform], ?_, by rw [T.eval_smul_transform, T.eval_smul_transform]; exact hc⟩
    rw [embedding_equivariant] at ha
    have := congrArg (level_action_equiv T g) ha
    rwa [map_mul, ambient_action_inv_cancel, induced_action_embedding, induced_action_embedding] at this
  · rintro ⟨j, f, -, h, -, transformed_vector_eigenvalue, h_diff_78, hx, ha, hc⟩
    refine ⟨j, T.ρ g⁻¹ f, mem_bottom_filtration _, T.ρ g⁻¹ h, mem_bottom_filtration _, ideal_tuple_action g⁻¹ transformed_vector_eigenvalue, ideal_tuple_action g⁻¹ h_diff_78,
      by rwa [eval_action_1, inv_inv], ?_, by rw [eval_action_1, eval_action_1, inv_inv]; exact hc⟩
    rw [embedding_equivariant, ← induced_action_embedding, ← induced_action_embedding, ← map_mul, ha]

theorem inclusion_ne_zero_of_eval_ne_zero_2 {f : T.R} {x : T.X} (h : T.ev x f ≠ 0) : T.ι f ≠ 0 := by
  intro h0; apply h
  rw [IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm), map_zero]

theorem coordinate_ratio_mem_range_2 (m : T.PadicComplexRealization) (i0 l : m.κ) : T.ι (m.z l) / T.ι (m.z i0) ∈ T.φ.range :=
  (T.mem_range_iff_exists_quotient _).2 ⟨1, m.z l, m.z i0, m.map_zeta_ratio_inv_action l, m.map_zeta_ratio_inv_action i0, rfl⟩

def differential_span_coefficient (m : T.PadicComplexRealization) (i0 l : m.κ) : T.F := Classical.choose (RingHom.mem_range.1 (coordinate_ratio_mem_range_2 m i0 l))

theorem map_coordinate_ratio (m : T.PadicComplexRealization) (i0 l : m.κ) : T.φ (differential_span_coefficient m i0 l) = T.ι (m.z l) / T.ι (m.z i0) :=
  Classical.choose_spec (RingHom.mem_range.1 (coordinate_ratio_mem_range_2 m i0 l))

theorem sum_derivation_apply_1 {ι : Type} (s : Finset ι) (D : ι → Derivation ℤ T.F T.F) (a : T.F) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

theorem derivation_eq_sum_basis_1 (D : Derivation ℤ T.F T.F) (y : T.F) : D y = ∑ a, T.d.repr D a * T.d a y := by
  conv_lhs => rw [← T.d.sum_repr D]
  rw [sum_derivation_apply_1]
  simp only [Derivation.smul_apply, smul_eq_mul]

theorem derivation_eq_sum_partials_1 {n : ℕ} (hn : n = T.n) (t : Fin n → T.F) (d : Fin n → Derivation ℤ T.F T.F)
    (ht : ∀ i b, d i (t b) = if i = b then 1 else 0) (D : Derivation ℤ T.F T.F) (a : T.F) :
    D a = ∑ j, D (t j) * d j a := by
  subst hn
  have hNM : (Matrix.of fun i a => T.d.repr (d i) a) * (Matrix.of fun a b => T.d a (t b)) = 1 := by
    ext i b
    rw [Matrix.mul_apply, Matrix.one_apply, ← ht i b, derivation_eq_sum_basis_1 (d i) (t b)]
    rfl
  have hMN := mul_eq_one_comm.1 hNM
  have key : ∀ a'', ∑ j, (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'' = T.d.repr D a'' := by
    intro a''
    have := congrFun (show Matrix.vecMul (Matrix.vecMul (fun a => T.d.repr D a) (Matrix.of fun a b => T.d a (t b)))
        (Matrix.of fun i a => T.d.repr (d i) a) = fun a => T.d.repr D a by
      rw [Matrix.vecMul_vecMul, hMN, Matrix.vecMul_one]) a''
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply] at this
    exact this
  symm
  calc ∑ j, D (t j) * d j a
      = ∑ j, ∑ a'', (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'' * T.d a'' a := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [derivation_eq_sum_basis_1 D (t j), derivation_eq_sum_basis_1 (d j) a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a'', (∑ j, (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'') * T.d a'' a := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ a'', T.d.repr D a'' * T.d a'' a := Finset.sum_congr rfl fun a'' _ => by rw [key]
    _ = D a := (derivation_eq_sum_basis_1 D a).symm

theorem exists_generated_coordinate_chart (m : T.PadicComplexRealization) (x : T.X) : ∃ c : ConvexCoordinateChart m T.n, c.GeneratedFunctionAlgebra x := by
  obtain ⟨I, hI, -⟩ := m.scalar_eq_zero_of_tangent_relation x
  let t : Fin T.n → T.F := fun b => differential_span_coefficient m (I 0) (I b.succ)
  have hM : (Matrix.of fun a b => T.d a (t b)).det ≠ 0 := by
    intro h0
    have hj := m.jac I t (fun b => map_coordinate_ratio m (I 0) (I b.succ))
    rw [CompatibleLevelOperators.compact_chart_density_gluing, h0, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, mul_zero] at hj
    apply hI
    rw [map_mul, IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero, mul_zero]
  let d : Fin T.n → Derivation ℤ T.F T.F := fun i => ∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a
  refine ⟨⟨I, rfl, t, d, fun b => ⟨map_coordinate_ratio m (I 0) (I b.succ), fun i => ?_⟩⟩, hI⟩
  show (∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a) (t b) = _
  rw [sum_derivation_apply_1]
  simp only [Derivation.smul_apply, smul_eq_mul]
  have := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM)) i) b
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simpa only [Matrix.of_apply] using this

theorem derivation_algebraic_eq_zero {K : Type} [Field K] (ψ : Alg_100 →+* K) (D : Derivation ℤ K K) (q : Alg_100) : D (ψ q) = 0 := by
  have : CharZero K := charZero_of_injective_ringHom ψ.injective
  have h_loc_9630 : ∀ r : ℚ, D (r : K) = 0 := by
    intro r
    have hn : D (r.num : K) = 0 := by
      have := D.map_algebraMap r.num
      rwa [eq_intCast] at this
    have hd : D (r.den : K) = 0 := D.map_natCast r.den
    rw [Rat.cast_def, Derivation.leibniz_div, hn, hd, smul_zero, smul_zero, sub_zero, smul_zero]
  let D' : Derivation ℚ K K := Derivation.mk'
    { toFun := D, map_add' := D.map_add, map_smul' := fun r a => by
        rw [Rat.smul_def, Derivation.leibniz, h_loc_9630, smul_zero, add_zero, RingHom.id_apply, Rat.smul_def, smul_eq_mul] }
    (fun a b => D.leibniz a b)
  have hq : IsIntegral ℚ q := (Algebra.IsAlgebraic.isAlgebraic q).isIntegral
  have hsep : (minpoly ℚ q).Separable := (minpoly.irreducible hq).separable
  have hp0 := minpoly.aeval ℚ q
  have hp' := hsep.aeval_derivative_ne_zero hp0
  have h1 : Polynomial.aeval (ψ q) (minpoly ℚ q) = 0 := by
    rw [show ψ q = ψ.toRatAlgHom q from rfl, Polynomial.aeval_algHom_apply, hp0, map_zero]
  have h2 : Polynomial.aeval (ψ q) (Polynomial.derivative (minpoly ℚ q)) ≠ 0 := by
    rw [show ψ q = ψ.toRatAlgHom q from rfl, Polynomial.aeval_algHom_apply]
    exact fun h => hp' (ψ.toRatAlgHom.toRingHom.injective (h.trans (map_zero _).symm))
  have h3 := D'.map_aeval (minpoly ℚ q) (ψ q)
  rw [h1, map_zero, smul_eq_mul] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left h2

theorem subgroup_fixes_generators (m : T.PadicComplexRealization) {γ : T.G} (hγ : γ ∈ m.Γ) (l : m.κ) : T.ρ γ (m.z l) = m.z l :=
  (m.full _).2 (Algebra.subset_adjoin ⟨l, rfl⟩) γ hγ

theorem coordinate_ratio_invariant (m : T.PadicComplexRealization) {γ : T.G} (hγ : γ ∈ m.Γ) (i0 l : m.κ) : left_field_action T γ (differential_span_coefficient m i0 l) = differential_span_coefficient m i0 l :=
  T.φ.injective (by rw [embedding_equivariant, map_coordinate_ratio, map_div₀, induced_action_embedding, induced_action_embedding, subgroup_fixes_generators m hγ, subgroup_fixes_generators m hγ])

theorem field_action_inv_cancel_1 (γ : T.G) (a : T.F) : left_field_action T γ (left_field_action T γ⁻¹ a) = a :=
  T.φ.injective (by rw [embedding_equivariant, embedding_equivariant, ambient_action_inv_cancel])

theorem coordinate_derivation_equivariance (m : T.PadicComplexRealization) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) {γ : T.G} (hγ : γ ∈ m.Γ) (i : Fin T.n) (a : T.F)
    (ha : left_field_action T γ⁻¹ a = a) : left_field_action T γ (d i a) = d i a := by
  have h_loc_23031 : ∀ b, left_field_action T γ⁻¹ (t b) = t b := fun b => T.φ.injective (by
    rw [embedding_equivariant, ht, map_div₀, induced_action_embedding, induced_action_embedding, subgroup_fixes_generators m (inv_mem hγ), subgroup_fixes_generators m (inv_mem hγ)])
  let D' : Derivation ℤ T.F T.F := Derivation.mk'
    { toFun := fun a => left_field_action T γ (d i (left_field_action T γ⁻¹ a)),
      map_add' := fun a b => by simp only [map_add],
      map_smul' := fun r a => by simp only [map_zsmul, RingHom.id_apply] }
    (fun a b => by
      show left_field_action T γ (d i (left_field_action T γ⁻¹ (a * b))) = a • left_field_action T γ (d i (left_field_action T γ⁻¹ b)) + b • left_field_action T γ (d i (left_field_action T γ⁻¹ a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, field_action_inv_cancel_1, field_action_inv_cancel_1,
        smul_eq_mul, smul_eq_mul])
  have h_loc_23477 : ∀ b, D' (t b) = if i = b then 1 else 0 := by
    intro b
    show left_field_action T γ (d i (left_field_action T γ⁻¹ (t b))) = _
    rw [h_loc_23031, hdt]
    split_ifs <;> simp
  have h := derivation_eq_sum_partials_1 rfl t d hdt D' a
  simp only [h_loc_23477, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  have h2 : D' a = left_field_action T γ (d i a) := by show left_field_action T γ (d i (left_field_action T γ⁻¹ a)) = _; rw [ha]
  rw [← h2, h]

theorem coordinate_derivation_at_point_1 (m : T.PadicComplexRealization) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) (x : T.X) (hx : T.ev x (m.z (I 0) * m.J I) ≠ 0)
    (i : Fin T.n) (l : m.κ) : d i (differential_span_coefficient m (I 0) l) ∈ orbit_subring T m.Γ x := by
  set u := differential_span_coefficient m (I 0) l with hu
  have blo_104 : T.ev x (m.J I) ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hx)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ a', T.d a' u = ∑ j, T.d a' (t j) * d j u := fun a' => derivation_eq_sum_partials_1 rfl t d hdt (T.d a') u
  have hI0 : (Function.update I i.succ l) 0 = I 0 := Function.update_of_ne (Fin.succ_ne_zero i).symm l I
  have h_loc_18595 : ∀ b, T.φ ((Function.update t i u) b) = T.ι (m.z ((Function.update I i.succ l) b.succ)) / T.ι (m.z ((Function.update I i.succ l) 0)) := by
    intro b; rw [hI0]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, Function.update_self]; exact map_coordinate_ratio m (I 0) l
    · rw [Function.update_of_ne hb, Function.update_of_ne (fun h => hb (Fin.succ_injective _ h))]; exact ht b
  have hM' : (Matrix.of fun a b => T.d a ((Function.update t i u) b)) = (Matrix.of fun a b => T.d a (t b)) * Matrix.updateCol 1 i (fun j => d j u) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.of_apply]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, parabolic_lie_automorphism_exp_of_nilpotent_ad a]; simp only [Matrix.updateCol_self, Matrix.of_apply]
    · rw [Function.update_of_ne hb]
      simp only [Matrix.updateCol_ne hb, Matrix.one_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hdet' : (Matrix.of fun a b => T.d a ((Function.update t i u) b)).det = (Matrix.of fun a b => T.d a (t b)).det * d i u := by
    rw [hM', Matrix.det_mul, ← Matrix.cramer_apply, Matrix.cramer_one]; rfl
  have hvol : T.compact_chart_density_gluing (Function.update t i u) = T.compact_chart_density_gluing t * (T.φ (d i u)) ^ T.k := by
    rw [CompatibleLevelOperators.compact_chart_density_gluing, CompatibleLevelOperators.compact_chart_density_gluing, hdet', mul_pow]; simp only [map_mul, map_pow]; ring
  have hJ' : T.ι (m.J (Function.update I i.succ l)) = T.ι (m.J I) * T.φ (d i u) ^ T.k := by
    rw [m.jac (Function.update I i.succ l) (Function.update t i u) h_loc_18595, m.jac I t ht, hvol, hI0]; ring

  have hint : IsIntegral T.R (T.ι (m.J I) * T.φ (d i u)) := by
    refine ⟨Polynomial.X ^ T.k - Polynomial.C (m.J I ^ (T.k - 1) * m.J (Function.update I i.succ l)),
      Polynomial.monic_X_pow_sub_C _ T.kpos.ne', ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_mul, map_pow, hJ', mul_pow, sub_eq_zero]
    calc T.ι (m.J I) ^ T.k * T.φ (d i u) ^ T.k = T.ι (m.J I) ^ (T.k - 1 + 1) * T.φ (d i u) ^ T.k := by
          rw [Nat.sub_add_cancel T.kpos]
      _ = _ := by ring
  obtain ⟨tendsto_inv_pow_at_top_zero, hr0⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have h_mem_1789 : tendsto_inv_pow_at_top_zero ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ := by
    intro γ hγ
    apply IsFractionRing.injective T.R T.Ω
    rw [← induced_action_embedding, hr0, map_mul, induced_action_embedding, m.lift_period_matrix I γ hγ, ← embedding_equivariant,
      coordinate_derivation_equivariance m I t d ht hdt hγ i u (coordinate_ratio_invariant m (inv_mem hγ) (I 0) l)]
  have h_ne_zero_1164 : T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k) ≠ 0 := by
    intro h0; apply blo_104
    have hj := m.jac I t ht
    rw [CompatibleLevelOperators.compact_chart_density_gluing, h0, mul_zero, mul_zero] at hj
    rw [IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero]
  obtain ⟨derivation_coordinate_eq_sum, f1, g1, hf1, hg1, he1⟩ :=
    (T.mem_range_iff_exists_quotient _).1 (RingHom.mem_range_self T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k))
  have hg10 : g1 ≠ 0 := by rintro rfl; apply h_ne_zero_1164; rw [he1, map_zero, div_zero]
  have h_ne_zero_557 : T.ι g1 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hg10
  have h_le_5412 : m.J I * g1 = m.z (I 0) ^ (T.k * (T.n + 1)) * (T.ν * f1) := by
    apply IsFractionRing.injective T.R T.Ω
    have hj := m.jac I t ht
    rw [CompatibleLevelOperators.compact_chart_density_gluing, he1] at hj
    rw [map_mul, hj, map_mul, map_pow, map_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ h_ne_zero_557]
  have h_loc_17492 : T.ideal_tuple_condition (T.k * (T.n + 1) + 1) (m.J I) := by
    apply homogeneous_of_mul_right hg10 hg1
    rw [h_le_5412, show T.k * (T.n + 1) + 1 + derivation_coordinate_eq_sum = 1 * (T.k * (T.n + 1)) + (1 + derivation_coordinate_eq_sum) by ring]
    exact ideal_tuple_condition_mul_3 (homogeneous_pow (m.map_zeta_ratio_inv_action (I 0)) _) (ideal_tuple_condition_mul_3 T.denominator_ne_zero_and_spec.2 hf1)
  have h_loc_14174 : T.ideal_tuple_condition (T.k * (T.n + 1) + 1) tendsto_inv_pow_at_top_zero := by
    obtain ⟨deriv_eq_sub_base_value, f2, g2, hf2, hg2, intertwine_transformed_operator⟩ := (T.mem_range_iff_exists_quotient _).1 (RingHom.mem_range_self T.φ (d i u))
    by_cases h_le_3357 : g2 = 0
    · have h0 : tendsto_inv_pow_at_top_zero = 0 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [hr0, intertwine_transformed_operator, h_le_3357, map_zero, div_zero, mul_zero]
      rw [h0]; exact ideal_tuple_zero_3 _
    · apply homogeneous_of_mul_right h_le_3357 hg2
      have h1 : tendsto_inv_pow_at_top_zero * g2 = m.J I * f2 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [map_mul, map_mul, hr0, intertwine_transformed_operator, mul_assoc,
          div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 h_le_3357)]
      rw [h1]; exact ideal_tuple_condition_mul_3 h_loc_17492 hf2
  exact ⟨T.ev x tendsto_inv_pow_at_top_zero / T.ev x (m.J I), T.k * (T.n + 1) + 1, tendsto_inv_pow_at_top_zero, h_mem_1789, m.J I, m.lift_period_matrix I, h_loc_14174, h_loc_17492, blo_104,
    by rw [hr0, mul_comm], div_mul_cancel₀ _ blo_104⟩

theorem eval_homogeneous_smul_2 {σ R S : Type} [Fintype σ] [CommSemiring R] [CommSemiring S] (f : R →+* S) (v : σ → S) (c : S)
    {Q : MvPolynomial σ R} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    MvPolynomial.eval₂ f (fun l => c * v l) Q = c ^ i * MvPolynomial.eval₂ f v Q := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ l, e l = i := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hQ (MvPolynomial.mem_support_iff.1 he)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

theorem eval_aeval_coordinates_1 (m : T.PadicComplexRealization) (x : T.X) (Q : MvPolynomial m.κ Alg_100) :
    T.ev x (MvPolynomial.aeval m.z Q) = MvPolynomial.aeval (fun l => T.ev x (m.z l)) Q := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem homogeneous_aeval_mem_grade (m : T.PadicComplexRealization) {Q : MvPolynomial m.κ Alg_100} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    T.ideal_tuple_condition i (MvPolynomial.aeval m.z Q) := homogeneous_iff_eval_smul.2 fun s x => by
  rw [eval_aeval_coordinates_1, eval_aeval_coordinates_1]
  have h : (fun l => T.ev (s • x) (m.z l)) = fun l => s.1 * T.ev x (m.z l) :=
    funext fun l => by rw [homogeneous_iff_eval_smul.1 (m.map_zeta_ratio_inv_action l) s x, pow_one]
  rw [h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval_homogeneous_smul_2 _ _ _ hQ]

def algebraic_numbers_map (T : CompatibleLevelOperators) : Alg_100 →+* T.F :=
  lift_ring_hom_of_range_1 T (T.ι.comp (algebraMap Alg_100 T.R)) (fun q => (T.mem_range_iff_exists_quotient _).2 ⟨0, algebraMap Alg_100 T.R q, 1, ideal_tuple_algebraic_constant q, ideal_tuple_one_1,
    by rw [RingHom.comp_apply, map_one, div_one]⟩)

theorem map_algebraic_numbers (q : Alg_100) : T.φ (algebraic_numbers_map T q) = T.ι (algebraMap Alg_100 T.R q) := map_lift_through_field_map T _ _ q

theorem exists_val_derivative (m : T.PadicComplexRealization) {n : ℕ} (c : ConvexCoordinateChart m n) (x : T.X) (hx : c.GeneratedFunctionAlgebra x) (i : Fin n) (a : T.F) (z : ℂ)
    (ha : Val m.Γ x a z) : ∃ z', Val m.Γ x (c.d i a) z' := by
  obtain ⟨I, hn, t, d, ht⟩ := c
  subst hn
  have hx' : T.ev x (m.z (I 0) * m.J I) ≠ 0 := hx
  have mem_base_of_mem_dvr_localizations : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)) := fun b => (ht b).1
  have hdt : ∀ i b, d i (t b) = if i = b then 1 else 0 := fun i b => (ht b).2 i
  have h_loc_8439 : T.ev x (m.z (I 0)) ≠ 0 := left_ne_zero_of_mul (by rwa [map_mul] at hx')
  have h_ne_zero_586 : T.ι (m.z (I 0)) ≠ 0 := inclusion_ne_zero_of_eval_ne_zero_2 h_loc_8439
  have lift_intertwining_and_commutation : ∀ l, m.z l ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ := fun l γ hγ => subgroup_fixes_generators m hγ l
  have hu : ∀ l, differential_span_coefficient m (I 0) l ∈ orbit_subring T m.Γ x := fun l =>
    ⟨T.ev x (m.z l) / T.ev x (m.z (I 0)), 1, m.z l, lift_intertwining_and_commutation l, m.z (I 0), lift_intertwining_and_commutation _, m.map_zeta_ratio_inv_action l, m.map_zeta_ratio_inv_action _, h_loc_8439,
      by rw [map_coordinate_ratio, div_mul_cancel₀ _ h_ne_zero_586], div_mul_cancel₀ _ h_loc_8439⟩
  have commute_adjoin_of_commute_pow : ∀ q, algebraic_numbers_map T q ∈ orbit_subring T m.Γ x := fun q =>
    ⟨T.ev x (algebraMap Alg_100 T.R q), 0, algebraMap Alg_100 T.R q, fun γ _ => AlgEquiv.commutes _ _, 1, one_mem_fixed,
      ideal_tuple_algebraic_constant q, ideal_tuple_one_1, by simp, by rw [map_algebraic_numbers, map_one, mul_one], by rw [map_one, mul_one]⟩
  have hψ : ∀ P : MvPolynomial m.κ Alg_100, MvPolynomial.eval₂Hom (algebraic_numbers_map T) (fun l => differential_span_coefficient m (I 0) l) P ∈ orbit_subring T m.Γ x ∧
      d i (MvPolynomial.eval₂Hom (algebraic_numbers_map T) (fun l => differential_span_coefficient m (I 0) l) P) ∈ orbit_subring T m.Γ x := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C q =>
      rw [MvPolynomial.eval₂Hom_C, derivation_algebraic_eq_zero (algebraic_numbers_map T) (d i) q]
      exact ⟨commute_adjoin_of_commute_pow q, (orbit_subring T m.Γ x).zero_mem⟩
    | add p q hp hq =>
      rw [map_add, map_add]
      exact ⟨(orbit_subring T m.Γ x).add_mem hp.1 hq.1, (orbit_subring T m.Γ x).add_mem hp.2 hq.2⟩
    | mul_X p l hp =>
      rw [map_mul, MvPolynomial.eval₂Hom_X', Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact ⟨(orbit_subring T m.Γ x).mul_mem hp.1 (hu l), (orbit_subring T m.Γ x).add_mem
        ((orbit_subring T m.Γ x).mul_mem hp.1 (coordinate_derivation_at_point_1 m I t d mem_base_of_mem_dvr_localizations hdt x hx' i l)) ((orbit_subring T m.Γ x).mul_mem (hu l) hp.2)⟩
  have h_ne_zero_111 : ∀ {j : ℕ} {f : T.R}, f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ → T.ideal_tuple_condition j f → ∃ P : MvPolynomial m.κ Alg_100,
      T.φ (MvPolynomial.eval₂Hom (algebraic_numbers_map T) (fun l => differential_span_coefficient m (I 0) l) P) * T.ι (m.z (I 0)) ^ j = T.ι f := by
    intro j f hf transformed_vector_eigenvalue
    obtain ⟨P, hP⟩ : ∃ P : MvPolynomial m.κ Alg_100, MvPolynomial.aeval m.z P = f := by
      have h1 : f ∈ (MvPolynomial.aeval (R := Alg_100) m.z).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]; exact (m.full f).1 hf
      exact (AlgHom.mem_range _).1 h1
    have hsum : f = ∑ i ∈ Finset.range (P.totalDegree + 1),
        MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent i P) := by
      rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
    obtain ⟨h1, h2⟩ := homogeneous_components_unique transformed_vector_eigenvalue (fun i => homogeneous_aeval_mem_grade m (MvPolynomial.homogeneousComponent_isHomogeneous i P)) hsum
    have h_loc_7991 : f = MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent j P) := by
      by_cases hj : j ∈ Finset.range (P.totalDegree + 1)
      · have := h1 j hj
        rw [if_pos rfl] at this
        exact this.symm
      · rw [h2 hj, MvPolynomial.homogeneousComponent_eq_zero, map_zero]
        simpa [Finset.mem_range, not_lt] using hj
    refine ⟨MvPolynomial.homogeneousComponent j P, ?_⟩
    have hc : T.φ.comp (algebraic_numbers_map T) = T.ι.comp (algebraMap Alg_100 T.R) := RingHom.ext fun q => map_algebraic_numbers q
    have hu' : (T.φ ∘ fun l => differential_span_coefficient m (I 0) l) = fun l => (T.ι (m.z (I 0)))⁻¹ * (T.ι ∘ m.z) l :=
      funext fun l => by simp only [Function.comp, map_coordinate_ratio, div_eq_inv_mul]
    rw [h_loc_7991, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, hc, hu',
      eval_homogeneous_smul_2 _ _ _ (MvPolynomial.homogeneousComponent_isHomogeneous j P), MvPolynomial.aeval_def,
      MvPolynomial.eval₂_comp_left T.ι, inv_pow, inv_mul_eq_div, div_mul_cancel₀ _ (pow_ne_zero _ h_ne_zero_586)]
  obtain ⟨j, f, hf, g, hg, transformed_vector_eigenvalue, con_105, hgx, ha', hc⟩ := ha
  obtain ⟨P, hP⟩ := h_ne_zero_111 hf transformed_vector_eigenvalue
  obtain ⟨Q, hQ⟩ := h_ne_zero_111 hg con_105
  have h_ne_zero_1218 : T.ev x (m.z (I 0) ^ j) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ h_loc_8439
  have h_loc_8246 : Val m.Γ x (MvPolynomial.eval₂Hom (algebraic_numbers_map T) (fun l => differential_span_coefficient m (I 0) l) Q)
      (T.ev x g / T.ev x (m.z (I 0) ^ j)) :=
    ⟨j, g, hg, m.z (I 0) ^ j, fixed_subring_pow_mem (lift_intertwining_and_commutation _) j, con_105, by have h := homogeneous_pow (m.map_zeta_ratio_inv_action (I 0)) j; rwa [one_mul] at h, h_ne_zero_1218,
      by rw [map_pow]; exact hQ, div_mul_cancel₀ _ h_ne_zero_1218⟩
  have h_ne_zero_983 : MvPolynomial.eval₂Hom (algebraic_numbers_map T) (fun l => differential_span_coefficient m (I 0) l) Q ≠ 0 := by
    intro h0; apply inclusion_ne_zero_of_eval_ne_zero_2 hgx; rw [← hQ, h0, map_zero, zero_mul]
  have hinv : (MvPolynomial.eval₂Hom (algebraic_numbers_map T) (fun l => differential_span_coefficient m (I 0) l) Q)⁻¹ ∈ orbit_subring T m.Γ x :=
    ⟨_, val_inv_3 h_loc_8246 (div_ne_zero hgx h_ne_zero_1218)⟩
  have ha_mem : a ∈ orbit_subring T m.Γ x := ⟨z, j, f, hf, g, hg, transformed_vector_eigenvalue, con_105, hgx, ha', hc⟩
  have key : a * MvPolynomial.eval₂Hom (algebraic_numbers_map T) (fun l => differential_span_coefficient m (I 0) l) Q =
      MvPolynomial.eval₂Hom (algebraic_numbers_map T) (fun l => differential_span_coefficient m (I 0) l) P := T.φ.injective (by
    apply mul_right_cancel₀ (pow_ne_zero j h_ne_zero_586)
    rw [map_mul, mul_assoc, hQ, hP, ha'])
  have hda : d i a = (d i (MvPolynomial.eval₂Hom (algebraic_numbers_map T) (fun l => differential_span_coefficient m (I 0) l) P) -
      a * d i (MvPolynomial.eval₂Hom (algebraic_numbers_map T) (fun l => differential_span_coefficient m (I 0) l) Q)) *
      (MvPolynomial.eval₂Hom (algebraic_numbers_map T) (fun l => differential_span_coefficient m (I 0) l) Q)⁻¹ := by
    have h := congrArg (d i) key
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
    rw [eq_mul_inv_iff_mul_eq₀ h_ne_zero_983]
    linear_combination h
  show d i a ∈ orbit_subring T m.Γ x
  rw [hda]
  exact (orbit_subring T m.Γ x).mul_mem ((orbit_subring T m.Γ x).sub_mem (hψ P).2 ((orbit_subring T m.Γ x).mul_mem ha_mem (hψ Q).2)) hinv

end h_arg_5198

theorem prime_field_principle_holds_1 : prime_field_principle := by
  intro T
  refine ⟨exists_evaluation_subring T, exists_valuation_preserving_realization T, fun m n => ⟨fun hn x => ?_, fun c => ⟨fun D a => ?_,
    fun x hx i a z ha => exists_val_derivative m c x hx i a z ha⟩⟩⟩
  · subst hn; exact exists_generated_coordinate_chart m x
  · obtain ⟨I, hn, t, d, ht⟩ := c
    subst hn
    exact derivation_eq_sum_partials_1 rfl t d (fun i b => (ht b).2 i) D a

end finite_scale_index.valuation_matrix_subring
