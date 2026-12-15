import Mathlib
import P.AffineRelationSystem_M94191

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring

open valuation_polynomial_data_1 (CompatibleLevelOperators Alg_100 SurjectiveParabolicLieEndomorphism)

section h_arg_1610
variable {T : CompatibleLevelOperators}

theorem homogeneous_iff_eval_smul_1 {j : ℕ} {f : T.R} : T.ideal_tuple_condition j f ↔ ∀ (s : ℂˣ) x, T.ev (s • x) f = s.1 ^ j * T.ev x f := Iff.rfl

theorem ideal_tuple_zero_1 (j : ℕ) : T.ideal_tuple_condition j 0 := homogeneous_iff_eval_smul_1.2 fun s x => by simp

theorem ideal_tuple_zero_one : T.ideal_tuple_condition 0 1 := homogeneous_iff_eval_smul_1.2 fun s x => by simp

theorem ideal_tuple_condition_constant (q : Alg_100) : T.ideal_tuple_condition 0 (algebraMap Alg_100 T.R q) := homogeneous_iff_eval_smul_1.2 fun s x => by simp

theorem ideal_tuple_condition_mul_1 {i j : ℕ} {f g : T.R} (hf : T.ideal_tuple_condition i f) (hg : T.ideal_tuple_condition j g) : T.ideal_tuple_condition (i + j) (f * g) :=
  homogeneous_iff_eval_smul_1.2 fun s x => by rw [map_mul, map_mul, homogeneous_iff_eval_smul_1.1 hf s x, homogeneous_iff_eval_smul_1.1 hg s x, pow_add]; ring

theorem ideal_tuple_add_3 {j : ℕ} {f g : T.R} (hf : T.ideal_tuple_condition j f) (hg : T.ideal_tuple_condition j g) : T.ideal_tuple_condition j (f + g) :=
  homogeneous_iff_eval_smul_1.2 fun s x => by rw [map_add, map_add, homogeneous_iff_eval_smul_1.1 hf s x, homogeneous_iff_eval_smul_1.1 hg s x]; ring

theorem ideal_tuple_neg_1 {j : ℕ} {f : T.R} (hf : T.ideal_tuple_condition j f) : T.ideal_tuple_condition j (-f) :=
  homogeneous_iff_eval_smul_1.2 fun s x => by rw [map_neg, map_neg, homogeneous_iff_eval_smul_1.1 hf s x]; ring

theorem ideal_tuple_condition_pow_2 {j : ℕ} {f : T.R} (hf : T.ideal_tuple_condition j f) (n : ℕ) : T.ideal_tuple_condition (j * n) (f ^ n) := by
  induction n with
  | zero => simpa using (ideal_tuple_zero_one (T := T))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ideal_tuple_condition_mul_1 ih hf

theorem eq_zero_of_ev_eq_zero {f : T.R} (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn Alg_100 id ({f} : Set T.R) := (linearIndepOn_singleton_iff Alg_100).2 hf
  have h3 := (linearIndepOn_singleton_iff ℂ).1 (T.ind _ h1)
  exact h3 (funext h)

theorem coeff_eq_of_sum_eq_monomial_1 (N l : ℕ) (c : ℕ → ℂ) (A : ℂ)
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

theorem components_eq_of_homogeneous_sum {N j : ℕ} {f : T.R} {g : ℕ → T.R} (hf : T.ideal_tuple_condition j f) (hg : ∀ i, T.ideal_tuple_condition i (g i))
    (h : f = ∑ i ∈ Finset.range N, g i) :
    (∀ i ∈ Finset.range N, g i = if i = j then f else 0) ∧ (j ∉ Finset.range N → f = 0) := by
  have key : ∀ x, (∀ i ∈ Finset.range N, T.ev x (g i) = if i = j then T.ev x f else 0) ∧
      (j ∉ Finset.range N → T.ev x f = 0) := by
    intro x
    apply coeff_eq_of_sum_eq_monomial_1 N j (fun i => T.ev x (g i)) (T.ev x f)
    intro s hs
    have e := homogeneous_iff_eval_smul_1.1 hf (Units.mk0 s hs) x
    rw [Units.val_mk0] at e
    calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (g i)
        = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (g i) := Finset.sum_congr rfl fun i _ => by
          rw [homogeneous_iff_eval_smul_1.1 (hg i) (Units.mk0 s hs) x, Units.val_mk0]
      _ = T.ev (Units.mk0 s hs • x) f := by rw [h, map_sum]
      _ = s ^ j * T.ev x f := e
  refine ⟨fun i hi => ?_, fun hj => eq_zero_of_ev_eq_zero fun x => (key x).2 hj⟩
  by_cases hij : i = j
  · rw [if_pos hij]
    apply sub_eq_zero.1
    apply eq_zero_of_ev_eq_zero; intro x
    rw [map_sub, (key x).1 i hi, if_pos hij, sub_self]
  · rw [if_neg hij]
    apply eq_zero_of_ev_eq_zero; intro x
    rw [(key x).1 i hi, if_neg hij]

theorem ideal_tuple_condition_cancel_right {j l : ℕ} {a g : T.R} (hg0 : g ≠ 0) (hg : T.ideal_tuple_condition j g) (h_le_4758 : T.ideal_tuple_condition (l + j) (a * g)) : T.ideal_tuple_condition l a := by
  obtain ⟨N, c, hc, ha⟩ := T.transfer_invariant_valuation_predicate a
  have house_zero_2 : ∀ i ∈ Finset.range N, i ≠ l → c i = 0 := by
    intro i hi intermediate_valuation_condition_holds_2
    have hm : c i * g = 0 := by
      apply eq_zero_of_ev_eq_zero; intro x
      rw [map_mul]
      by_cases hgx : T.ev x g = 0
      · rw [hgx, mul_zero]
      · have hp := (coeff_eq_of_sum_eq_monomial_1 N l (fun i => T.ev x (c i)) (T.ev x a) ?_).1 i hi
        · have hp' : T.ev x (c i) = if i = l then T.ev x a else 0 := hp
          rw [hp', if_neg intermediate_valuation_condition_holds_2, zero_mul]
        · intro s hs
          have e1 := homogeneous_iff_eval_smul_1.1 h_le_4758 (Units.mk0 s hs) x
          have e2 := homogeneous_iff_eval_smul_1.1 hg (Units.mk0 s hs) x
          rw [Units.val_mk0] at e1 e2
          have spe_100 : T.ev (Units.mk0 s hs • x) a = s ^ l * T.ev x a := by
            rw [map_mul, e2, map_mul, pow_add] at e1
            have hsj : s ^ j * T.ev x g ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) hgx
            apply mul_right_cancel₀ hsj
            rw [e1]; ring
          calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (c i)
              = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (c i) := Finset.sum_congr rfl fun i _ => by
                rw [homogeneous_iff_eval_smul_1.1 (hc i) (Units.mk0 s hs) x, Units.val_mk0]
            _ = T.ev (Units.mk0 s hs • x) a := by rw [← map_sum, ← ha]
            _ = s ^ l * T.ev x a := spe_100
    exact (mul_eq_zero.1 hm).resolve_right hg0
  by_cases hl : l ∈ Finset.range N
  · rw [ha, Finset.sum_eq_single_of_mem l hl (fun i hi intermediate_valuation_condition_holds_2 => house_zero_2 i hi intermediate_valuation_condition_holds_2)]
    exact hc l
  · rw [ha, Finset.sum_eq_zero (fun i hi => house_zero_2 i hi (fun h => hl (h ▸ hi)))]
    exact ideal_tuple_zero_1 l

theorem mul_mem_fixed {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.exists_base_coordinates_of_galois_stable_line A) (hg : g ∈ T.exists_base_coordinates_of_galois_stable_line A) : f * g ∈ T.exists_base_coordinates_of_galois_stable_line A :=
  fun γ hγ => by rw [map_mul, hf γ hγ, hg γ hγ]
theorem add_mem_fixed_ring_1 {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.exists_base_coordinates_of_galois_stable_line A) (hg : g ∈ T.exists_base_coordinates_of_galois_stable_line A) : f + g ∈ T.exists_base_coordinates_of_galois_stable_line A :=
  fun γ hγ => by rw [map_add, hf γ hγ, hg γ hγ]
theorem neg_mem_fixed_ring {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.exists_base_coordinates_of_galois_stable_line A) : -f ∈ T.exists_base_coordinates_of_galois_stable_line A :=
  fun γ hγ => by rw [map_neg, hf γ hγ]
theorem one_mem_fixed_1 {A : Subgroup T.G} : (1 : T.R) ∈ T.exists_base_coordinates_of_galois_stable_line A := fun γ _ => map_one _
theorem zero_mem_fixed_ring {A : Subgroup T.G} : (0 : T.R) ∈ T.exists_base_coordinates_of_galois_stable_line A := fun γ _ => map_zero _
theorem pow_mem_torsion_subring {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.exists_base_coordinates_of_galois_stable_line A) (n : ℕ) : f ^ n ∈ T.exists_base_coordinates_of_galois_stable_line A :=
  fun γ hγ => by rw [map_pow, hf γ hγ]
theorem mem_fixed_torsion_bot (f : T.R) : f ∈ T.exists_base_coordinates_of_galois_stable_line ⊥ := fun γ hγ => by
  rw [Subgroup.mem_bot.1 hγ, map_one, AlgEquiv.one_apply]

variable {A : Subgroup T.G} {x : T.X}

theorem valuation_unique {a : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x a c') : c = c' := by
  obtain ⟨j, f, -, g, -, -, -, hg, ha, hc⟩ := h
  obtain ⟨j', f', -, g', -, -, -, hg', ha', hc'⟩ := h'
  have e : f * g' = f' * g := IsFractionRing.injective T.R T.Ω (by rw [map_mul, map_mul, ← ha, ← ha']; ring)
  have e2 := congrArg (T.ev x) e
  rw [map_mul, map_mul, ← hc, ← hc'] at e2
  have : (c - c') * (T.ev x g * T.ev x g') = 0 := by linear_combination e2
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hg hg')

theorem val_add_3 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a + b) (c + c') := by
  obtain ⟨j, f, hf, g, hg, transformed_vector_eigenvalue, con_105, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', h_diff_50, h_le_2147, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * g' + f' * g, add_mem_fixed_ring_1 (mul_mem_fixed hf hg') (mul_mem_fixed hf' hg), g * g', mul_mem_fixed hg hg',
    ideal_tuple_add_3 (ideal_tuple_condition_mul_1 transformed_vector_eigenvalue h_le_2147) (by rw [add_comm]; exact ideal_tuple_condition_mul_1 h_diff_50 con_105), ideal_tuple_condition_mul_1 con_105 h_le_2147,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_add, map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_add, map_mul]; rw [← hc, ← hc']; ring

theorem val_mul_2 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a * b) (c * c') := by
  obtain ⟨j, f, hf, g, hg, transformed_vector_eigenvalue, con_105, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', h_diff_50, h_le_2147, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * f', mul_mem_fixed hf hf', g * g', mul_mem_fixed hg hg', ideal_tuple_condition_mul_1 transformed_vector_eigenvalue h_diff_50, ideal_tuple_condition_mul_1 con_105 h_le_2147,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_mul]; rw [← hc, ← hc']; ring

theorem val_neg_1 {a : T.F} {c : ℂ} (h : Val A x a c) : Val A x (-a) (-c) := by
  obtain ⟨j, f, hf, g, hg, transformed_vector_eigenvalue, con_105, hx, ha, hc⟩ := h
  refine ⟨j, -f, neg_mem_fixed_ring hf, g, hg, ideal_tuple_neg_1 transformed_vector_eigenvalue, con_105, hx, ?_, ?_⟩
  · simp only [map_neg]; rw [← ha]; ring
  · simp only [map_neg]; rw [← hc]; ring

theorem val_zero_4 : Val A x (0 : T.F) 0 :=
  ⟨0, 0, zero_mem_fixed_ring, 1, one_mem_fixed_1, ideal_tuple_zero_1 0, ideal_tuple_zero_one, by simp, by simp, by simp⟩

theorem val_one_4 : Val A x (1 : T.F) 1 :=
  ⟨0, 1, one_mem_fixed_1, 1, one_mem_fixed_1, ideal_tuple_zero_one, ideal_tuple_zero_one, by simp, by simp, by simp⟩

theorem val_inv_4 {a : T.F} {c : ℂ} (h : Val A x a c) (hc0 : c ≠ 0) : Val A x a⁻¹ c⁻¹ := by
  obtain ⟨j, f, hf, g, hg, transformed_vector_eigenvalue, con_105, hx, ha, hc⟩ := h
  have hfx : T.ev x f ≠ 0 := by rw [← hc]; exact mul_ne_zero hc0 hx
  have eq_zero_of_rat_mul_integral : T.ι f ≠ 0 := by
    intro h0; apply hfx
    rw [(IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm)), map_zero]
  have hφ : T.φ a ≠ 0 := by intro h0; apply eq_zero_of_rat_mul_integral; rw [← ha, h0, zero_mul]
  refine ⟨j, g, hg, f, hf, con_105, transformed_vector_eigenvalue, hfx, ?_, ?_⟩
  · rw [map_inv₀, ← ha]; field_simp
  · rw [← hc]; field_simp

end h_arg_1610

def point_subring (T : CompatibleLevelOperators) (A : Subgroup T.G) (x : T.X) : Subring T.F where
  carrier := {a | ∃ c, Val A x a c}
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, val_mul_2 h h'⟩
  one_mem' := ⟨1, val_one_4⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, val_add_3 h h'⟩
  zero_mem' := ⟨0, val_zero_4⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, val_neg_1 h⟩

theorem mem_evaluation_domain_iff {T : CompatibleLevelOperators} {A : Subgroup T.G} {x : T.X} {a : T.F} : a ∈ point_subring T A x ↔ ∃ c, Val A x a c := Iff.rfl

def evaluation_hom (T : CompatibleLevelOperators) (A : Subgroup T.G) (x : T.X) : point_subring T A x →+* ℂ where
  toFun a := Classical.choose a.2
  map_one' := valuation_unique (Classical.choose_spec (point_subring T A x).one_mem) val_one_4
  map_mul' a b := valuation_unique (Classical.choose_spec (a * b).2) (val_mul_2 (Classical.choose_spec a.2) (Classical.choose_spec b.2))
  map_zero' := valuation_unique (Classical.choose_spec (point_subring T A x).zero_mem) val_zero_4
  map_add' a b := valuation_unique (Classical.choose_spec (a + b).2) (val_add_3 (Classical.choose_spec a.2) (Classical.choose_spec b.2))

theorem chosen_value_spec_1 {T : CompatibleLevelOperators} {A : Subgroup T.G} {x : T.X} (a : point_subring T A x) : Val A x a.1 (evaluation_hom T A x a) :=
  Classical.choose_spec a.2

theorem exists_local_evaluation (T : CompatibleLevelOperators) (A : Subgroup T.G) (x : T.X) : ∃ (L : Subring T.F) (ε : L →+* ℂ),
    (∀ a c, Val A x a c ↔ ∃ h : a ∈ L, ε ⟨a, h⟩ = c) ∧ ∀ a : L, ε a ≠ 0 → a.1⁻¹ ∈ L := by
  refine ⟨point_subring T A x, evaluation_hom T A x, fun a c => ⟨fun h => ⟨⟨c, h⟩, valuation_unique (chosen_value_spec_1 ⟨a, ⟨c, h⟩⟩) h⟩, ?_⟩, ?_⟩
  · rintro ⟨ha, rfl⟩; exact chosen_value_spec_1 ⟨a, ha⟩
  · intro a ha; exact ⟨_, val_inv_4 (chosen_value_spec_1 a) ha⟩

def lift_to_function_field {S : Type} [Ring S] (T : CompatibleLevelOperators) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) : T.F :=
  Classical.choose (RingHom.mem_range.1 (h s))

theorem map_chosen_preimage {S : Type} [Ring S] (T : CompatibleLevelOperators) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (lift_to_function_field T Ψ h s) = Ψ s := Classical.choose_spec (RingHom.mem_range.1 (h s))

def lift_ring_hom_of_range {S : Type} [Ring S] (T : CompatibleLevelOperators) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) : S →+* T.F where
  toFun := lift_to_function_field T Ψ h
  map_one' := T.φ.injective (by rw [map_chosen_preimage, map_one, map_one])
  map_mul' a b := T.φ.injective (by rw [map_chosen_preimage, map_mul, map_mul, map_chosen_preimage, map_chosen_preimage])
  map_zero' := T.φ.injective (by rw [map_chosen_preimage, map_zero, map_zero])
  map_add' a b := T.φ.injective (by rw [map_chosen_preimage, map_add, map_add, map_chosen_preimage, map_chosen_preimage])

theorem map_lift_to_function_field {S : Type} [Ring S] (T : CompatibleLevelOperators) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (lift_ring_hom_of_range T Ψ h s) = Ψ s := map_chosen_preimage T Ψ h s

section h_arg_12305
variable {T : CompatibleLevelOperators}

def level_ring_equiv (T : CompatibleLevelOperators) (g : T.G) : T.Ω ≃+* T.Ω := T.ext (T.ρ g).toRingEquiv

theorem action_on_embedded_element (g : T.G) (r : T.R) : level_ring_equiv T g (T.ι r) = T.ι (T.ρ g r) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ r

theorem action_inv_cancel_1 (g : T.G) (r : T.R) : T.ρ g (T.ρ g⁻¹ r) = r := by
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

theorem ambient_action_inv_cancel_1 (g : T.G) (y : T.Ω) : level_ring_equiv T g (level_ring_equiv T g⁻¹ y) = y := by
  have : ((level_ring_equiv T g).toRingHom.comp (level_ring_equiv T g⁻¹).toRingHom) = RingHom.id T.Ω := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors T.R)
    ext r
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingHom.id_apply]
    rw [action_on_embedded_element, action_on_embedded_element, action_inv_cancel_1]
  exact congrArg (fun ψ => ψ y) this

theorem eval_action_2 (g : T.G) (f : T.R) (x : T.X) : T.ev x (T.ρ g f) = T.ev (g⁻¹ • x) f := by
  have := T.eval_smul_transform g f (g⁻¹ • x)
  rwa [smul_inv_smul] at this

theorem ideal_tuple_condition_action_1 {j : ℕ} {f : T.R} (g : T.G) (hf : T.ideal_tuple_condition j f) : T.ideal_tuple_condition j (T.ρ g f) :=
  homogeneous_iff_eval_smul_1.2 fun s x => by rw [eval_action_2, eval_action_2, T.adjoint_commutator_estimate, homogeneous_iff_eval_smul_1.1 hf]

theorem action_mem_range (g : T.G) (a : T.F) : level_ring_equiv T g (T.φ a) ∈ T.φ.range := by
  obtain ⟨j, f, h, hf, hh, ha⟩ := (T.mem_range_iff_exists_quotient (T.φ a)).1 (RingHom.mem_range_self _ _)
  refine (T.mem_range_iff_exists_quotient _).2 ⟨j, T.ρ g f, T.ρ g h, ideal_tuple_condition_action_1 g hf, ideal_tuple_condition_action_1 g hh, ?_⟩
  rw [ha, map_div₀, action_on_embedded_element, action_on_embedded_element]

def level_field_action (T : CompatibleLevelOperators) (g : T.G) : T.F →+* T.F :=
  lift_ring_hom_of_range T ((level_ring_equiv T g).toRingHom.comp T.φ) (fun a => action_mem_range g a)

theorem map_level_action (g : T.G) (a : T.F) : T.φ (level_field_action T g a) = level_ring_equiv T g (T.φ a) :=
  map_lift_to_function_field T _ _ a

theorem exists_equivariant_realization_1 (T : CompatibleLevelOperators) : ∀ g : T.G, ∃ π, Int_100 g π ∧ ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c := by
  intro g
  refine ⟨level_field_action T g⁻¹, fun a => map_level_action g⁻¹ a, fun x a c => ⟨?_, ?_⟩⟩
  · rintro ⟨j, f, -, h, -, transformed_vector_eigenvalue, h_diff_78, hx, ha, hc⟩
    refine ⟨j, T.ρ g f, mem_fixed_torsion_bot _, T.ρ g h, mem_fixed_torsion_bot _, ideal_tuple_condition_action_1 g transformed_vector_eigenvalue, ideal_tuple_condition_action_1 g h_diff_78,
      by rwa [T.eval_smul_transform], ?_, by rw [T.eval_smul_transform, T.eval_smul_transform]; exact hc⟩
    rw [map_level_action] at ha
    have := congrArg (level_ring_equiv T g) ha
    rwa [map_mul, ambient_action_inv_cancel_1, action_on_embedded_element, action_on_embedded_element] at this
  · rintro ⟨j, f, -, h, -, transformed_vector_eigenvalue, h_diff_78, hx, ha, hc⟩
    refine ⟨j, T.ρ g⁻¹ f, mem_fixed_torsion_bot _, T.ρ g⁻¹ h, mem_fixed_torsion_bot _, ideal_tuple_condition_action_1 g⁻¹ transformed_vector_eigenvalue, ideal_tuple_condition_action_1 g⁻¹ h_diff_78,
      by rwa [eval_action_2, inv_inv], ?_, by rw [eval_action_2, eval_action_2, inv_inv]; exact hc⟩
    rw [map_level_action, ← action_on_embedded_element, ← action_on_embedded_element, ← map_mul, ha]

theorem inclusion_ne_zero_of_eval_ne_zero_1 {f : T.R} {x : T.X} (h : T.ev x f ≠ 0) : T.ι f ≠ 0 := by
  intro h0; apply h
  rw [IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm), map_zero]

theorem coordinate_ratio_mem_range_1 (m : T.PadicComplexRealization) (i0 l : m.κ) : T.ι (m.z l) / T.ι (m.z i0) ∈ T.φ.range :=
  (T.mem_range_iff_exists_quotient _).2 ⟨1, m.z l, m.z i0, m.map_zeta_ratio_inv_action l, m.map_zeta_ratio_inv_action i0, rfl⟩

def differential_span_entry_1 (m : T.PadicComplexRealization) (i0 l : m.κ) : T.F := Classical.choose (RingHom.mem_range.1 (coordinate_ratio_mem_range_1 m i0 l))

theorem map_coordinate_ratio_1 (m : T.PadicComplexRealization) (i0 l : m.κ) : T.φ (differential_span_entry_1 m i0 l) = T.ι (m.z l) / T.ι (m.z i0) :=
  Classical.choose_spec (RingHom.mem_range.1 (coordinate_ratio_mem_range_1 m i0 l))

theorem sum_derivation_apply {ι : Type} (s : Finset ι) (D : ι → Derivation ℤ T.F T.F) (a : T.F) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

theorem derivation_eq_sum_basis_2 (D : Derivation ℤ T.F T.F) (y : T.F) : D y = ∑ a, T.d.repr D a * T.d a y := by
  conv_lhs => rw [← T.d.sum_repr D]
  rw [sum_derivation_apply]
  simp only [Derivation.smul_apply, smul_eq_mul]

theorem derivation_eq_sum_partials {n : ℕ} (hn : n = T.n) (t : Fin n → T.F) (d : Fin n → Derivation ℤ T.F T.F)
    (ht : ∀ i b, d i (t b) = if i = b then 1 else 0) (D : Derivation ℤ T.F T.F) (a : T.F) :
    D a = ∑ j, D (t j) * d j a := by
  subst hn
  have hNM : (Matrix.of fun i a => T.d.repr (d i) a) * (Matrix.of fun a b => T.d a (t b)) = 1 := by
    ext i b
    rw [Matrix.mul_apply, Matrix.one_apply, ← ht i b, derivation_eq_sum_basis_2 (d i) (t b)]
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
        rw [derivation_eq_sum_basis_2 D (t j), derivation_eq_sum_basis_2 (d j) a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a'', (∑ j, (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'') * T.d a'' a := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ a'', T.d.repr D a'' * T.d a'' a := Finset.sum_congr rfl fun a'' _ => by rw [key]
    _ = D a := (derivation_eq_sum_basis_2 D a).symm

theorem exists_generating_coordinate_chart (m : T.PadicComplexRealization) (x : T.X) : ∃ c : ConvexCoordinateChart m T.n, c.GeneratedFunctionAlgebra x := by
  obtain ⟨I, hI, -⟩ := m.scalar_eq_zero_of_tangent_relation x
  let t : Fin T.n → T.F := fun b => differential_span_entry_1 m (I 0) (I b.succ)
  have hM : (Matrix.of fun a b => T.d a (t b)).det ≠ 0 := by
    intro h0
    have hj := m.jac I t (fun b => map_coordinate_ratio_1 m (I 0) (I b.succ))
    rw [CompatibleLevelOperators.compact_chart_density_gluing, h0, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, mul_zero] at hj
    apply hI
    rw [map_mul, IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero, mul_zero]
  let d : Fin T.n → Derivation ℤ T.F T.F := fun i => ∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a
  refine ⟨⟨I, rfl, t, d, fun b => ⟨map_coordinate_ratio_1 m (I 0) (I b.succ), fun i => ?_⟩⟩, hI⟩
  show (∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a) (t b) = _
  rw [sum_derivation_apply]
  simp only [Derivation.smul_apply, smul_eq_mul]
  have := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM)) i) b
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simpa only [Matrix.of_apply] using this

theorem derivation_algebraic_image_zero {K : Type} [Field K] (ψ : Alg_100 →+* K) (D : Derivation ℤ K K) (q : Alg_100) : D (ψ q) = 0 := by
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

theorem subgroup_fixes_coordinates (m : T.PadicComplexRealization) {γ : T.G} (hγ : γ ∈ m.Γ) (l : m.κ) : T.ρ γ (m.z l) = m.z l :=
  (m.full _).2 (Algebra.subset_adjoin ⟨l, rfl⟩) γ hγ

theorem coordinate_ratio_fixed_1 (m : T.PadicComplexRealization) {γ : T.G} (hγ : γ ∈ m.Γ) (i0 l : m.κ) : level_field_action T γ (differential_span_entry_1 m i0 l) = differential_span_entry_1 m i0 l :=
  T.φ.injective (by rw [map_level_action, map_coordinate_ratio_1, map_div₀, action_on_embedded_element, action_on_embedded_element, subgroup_fixes_coordinates m hγ, subgroup_fixes_coordinates m hγ])

theorem field_action_inv_cancel_2 (γ : T.G) (a : T.F) : level_field_action T γ (level_field_action T γ⁻¹ a) = a :=
  T.φ.injective (by rw [map_level_action, map_level_action, ambient_action_inv_cancel_1])

theorem derivation_coordinates_invariant (m : T.PadicComplexRealization) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) {γ : T.G} (hγ : γ ∈ m.Γ) (i : Fin T.n) (a : T.F)
    (ha : level_field_action T γ⁻¹ a = a) : level_field_action T γ (d i a) = d i a := by
  have h_loc_23031 : ∀ b, level_field_action T γ⁻¹ (t b) = t b := fun b => T.φ.injective (by
    rw [map_level_action, ht, map_div₀, action_on_embedded_element, action_on_embedded_element, subgroup_fixes_coordinates m (inv_mem hγ), subgroup_fixes_coordinates m (inv_mem hγ)])
  let D' : Derivation ℤ T.F T.F := Derivation.mk'
    { toFun := fun a => level_field_action T γ (d i (level_field_action T γ⁻¹ a)),
      map_add' := fun a b => by simp only [map_add],
      map_smul' := fun r a => by simp only [map_zsmul, RingHom.id_apply] }
    (fun a b => by
      show level_field_action T γ (d i (level_field_action T γ⁻¹ (a * b))) = a • level_field_action T γ (d i (level_field_action T γ⁻¹ b)) + b • level_field_action T γ (d i (level_field_action T γ⁻¹ a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, field_action_inv_cancel_2, field_action_inv_cancel_2,
        smul_eq_mul, smul_eq_mul])
  have h_loc_23477 : ∀ b, D' (t b) = if i = b then 1 else 0 := by
    intro b
    show level_field_action T γ (d i (level_field_action T γ⁻¹ (t b))) = _
    rw [h_loc_23031, hdt]
    split_ifs <;> simp
  have h := derivation_eq_sum_partials rfl t d hdt D' a
  simp only [h_loc_23477, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  have h2 : D' a = level_field_action T γ (d i a) := by show level_field_action T γ (d i (level_field_action T γ⁻¹ a)) = _; rw [ha]
  rw [← h2, h]

theorem coordinate_derivation_formula (m : T.PadicComplexRealization) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) (x : T.X) (hx : T.ev x (m.z (I 0) * m.J I) ≠ 0)
    (i : Fin T.n) (l : m.κ) : ∃ r, r ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ ∧ T.ideal_tuple_condition (T.k * (T.n + 1) + 1) r ∧
      T.φ (d i (differential_span_entry_1 m (I 0) l)) * T.ι (m.J I) = T.ι r := by
  set u := differential_span_entry_1 m (I 0) l with hu
  have blo_104 : T.ev x (m.J I) ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hx)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ a', T.d a' u = ∑ j, T.d a' (t j) * d j u := fun a' => derivation_eq_sum_partials rfl t d hdt (T.d a') u
  have hI0 : (Function.update I i.succ l) 0 = I 0 := Function.update_of_ne (Fin.succ_ne_zero i).symm l I
  have h_loc_18595 : ∀ b, T.φ ((Function.update t i u) b) = T.ι (m.z ((Function.update I i.succ l) b.succ)) / T.ι (m.z ((Function.update I i.succ l) 0)) := by
    intro b; rw [hI0]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, Function.update_self]; exact map_coordinate_ratio_1 m (I 0) l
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
    rw [← action_on_embedded_element, hr0, map_mul, action_on_embedded_element, m.lift_period_matrix I γ hγ, ← map_level_action,
      derivation_coordinates_invariant m I t d ht hdt hγ i u (coordinate_ratio_fixed_1 m (inv_mem hγ) (I 0) l)]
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
    apply ideal_tuple_condition_cancel_right hg10 hg1
    rw [h_le_5412, show T.k * (T.n + 1) + 1 + derivation_coordinate_eq_sum = 1 * (T.k * (T.n + 1)) + (1 + derivation_coordinate_eq_sum) by ring]
    exact ideal_tuple_condition_mul_1 (ideal_tuple_condition_pow_2 (m.map_zeta_ratio_inv_action (I 0)) _) (ideal_tuple_condition_mul_1 T.denominator_ne_zero_and_spec.2 hf1)
  have h_loc_14174 : T.ideal_tuple_condition (T.k * (T.n + 1) + 1) tendsto_inv_pow_at_top_zero := by
    obtain ⟨deriv_eq_sub_base_value, f2, g2, hf2, hg2, intertwine_transformed_operator⟩ := (T.mem_range_iff_exists_quotient _).1 (RingHom.mem_range_self T.φ (d i u))
    by_cases h_le_3357 : g2 = 0
    · have h0 : tendsto_inv_pow_at_top_zero = 0 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [hr0, intertwine_transformed_operator, h_le_3357, map_zero, div_zero, mul_zero]
      rw [h0]; exact ideal_tuple_zero_1 _
    · apply ideal_tuple_condition_cancel_right h_le_3357 hg2
      have h1 : tendsto_inv_pow_at_top_zero * g2 = m.J I * f2 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [map_mul, map_mul, hr0, intertwine_transformed_operator, mul_assoc,
          div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 h_le_3357)]
      rw [h1]; exact ideal_tuple_condition_mul_1 h_loc_17492 hf2
  exact ⟨tendsto_inv_pow_at_top_zero, h_mem_1789, h_loc_14174, by rw [hr0, mul_comm]⟩

theorem eval_homogeneous_mul {σ R S : Type} [Fintype σ] [CommSemiring R] [CommSemiring S] (f : R →+* S) (v : σ → S) (c : S)
    {Q : MvPolynomial σ R} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    MvPolynomial.eval₂ f (fun l => c * v l) Q = c ^ i * MvPolynomial.eval₂ f v Q := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ l, e l = i := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hQ (MvPolynomial.mem_support_iff.1 he)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

theorem ev_aeval_eq_aeval_ev (m : T.PadicComplexRealization) (x : T.X) (Q : MvPolynomial m.κ Alg_100) :
    T.ev x (MvPolynomial.aeval m.z Q) = MvPolynomial.aeval (fun l => T.ev x (m.z l)) Q := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem ideal_tuple_condition_aeval (m : T.PadicComplexRealization) {Q : MvPolynomial m.κ Alg_100} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    T.ideal_tuple_condition i (MvPolynomial.aeval m.z Q) := homogeneous_iff_eval_smul_1.2 fun s x => by
  rw [ev_aeval_eq_aeval_ev, ev_aeval_eq_aeval_ev]
  have h : (fun l => T.ev (s • x) (m.z l)) = fun l => s.1 * T.ev x (m.z l) :=
    funext fun l => by rw [homogeneous_iff_eval_smul_1.1 (m.map_zeta_ratio_inv_action l) s x, pow_one]
  rw [h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval_homogeneous_mul _ _ _ hQ]

def algebraic_number_hom (T : CompatibleLevelOperators) : Alg_100 →+* T.F :=
  lift_ring_hom_of_range T (T.ι.comp (algebraMap Alg_100 T.R)) (fun q => (T.mem_range_iff_exists_quotient _).2 ⟨0, algebraMap Alg_100 T.R q, 1, ideal_tuple_condition_constant q, ideal_tuple_zero_one,
    by rw [RingHom.comp_apply, map_one, div_one]⟩)

theorem map_algebraic_constant (q : Alg_100) : T.φ (algebraic_number_hom T q) = T.ι (algebraMap Alg_100 T.R q) := map_lift_to_function_field T _ _ q


end h_arg_12305

section h_arg_13465
variable {T : CompatibleLevelOperators}

theorem exists_power_linear_combination (m : T.PadicComplexRealization) (u : T.X → T.R) (hu : ∀ x, u x ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ ∧ T.ev x (u x) ≠ 0) :
    ∃ (r : ℕ) (x : Fin r → T.X), ∀ c ∈ m.χ, ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, b j ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ) ∧
      m.compare_compatible_matrix_images c ^ k = ∑ j, b j * u (x j) := by
  classical
  have hrep : ∀ x, ∃ P : MvPolynomial m.κ Alg_100, MvPolynomial.aeval m.z P = u x := fun x => by
    have h1 : u x ∈ (MvPolynomial.aeval (R := Alg_100) m.z).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (m.full _).1 (hu x).1
    exact (AlgHom.mem_range _).1 h1
  choose LocalScaleSystem hPx using hrep
  have h_mem_1972 : ∀ c ∈ m.χ, MvPolynomial.monomial c (1 : Alg_100) ∈
      (RingHom.ker (MvPolynomial.aeval (R := Alg_100) m.z) ⊔ Ideal.span (Set.range LocalScaleSystem)).radical := by
    intro c hc
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine MvPolynomial.mem_vanishingIdeal_iff.2 fun w hw => ?_
    rw [MvPolynomial.mem_zeroLocus_iff] at hw
    by_contra eva_108
    have hsupp : ∀ i ∈ c.support, w i ≠ 0 := by
      intro i hi h0; apply eva_108
      rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
      exact Finset.prod_eq_zero hi (by rw [h0, zero_pow (Finsupp.mem_support_iff.1 hi)])
    obtain ⟨x', hx'⟩ := (m.homogeneous_system_of_integral_extension w).2 ⟨⟨c, hc, hsupp⟩, fun P hP => hw P (Ideal.mem_sup_left (RingHom.mem_ker.2 hP))⟩
    have h0 := hw (LocalScaleSystem x') (Ideal.mem_sup_right (Ideal.subset_span ⟨x', rfl⟩))
    apply (hu x').2
    rw [← hPx x', ev_aeval_eq_aeval_ev, ← hx']
    exact h0
  have hc : ∀ c ∈ m.χ, ∃ (k : ℕ) (T' : Finset (MvPolynomial m.κ Alg_100)), (T' : Set _) ⊆ Set.range LocalScaleSystem ∧
      ∃ p ∈ RingHom.ker (MvPolynomial.aeval (R := Alg_100) m.z), ∃ q ∈ Submodule.span (MvPolynomial m.κ Alg_100) (T' : Set _),
        p + q = (MvPolynomial.monomial c (1 : Alg_100)) ^ k := by
    intro c hc
    obtain ⟨k, hk⟩ := h_mem_1972 c hc
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 hk
    obtain ⟨T', hT', h_loc_17165⟩ := Submodule.mem_span_finite_of_mem_span hq
    exact ⟨k, T', hT', p, hp, q, h_loc_17165, hpq⟩
  choose! dot_product_ad_eq relation_witness_compatible hme_102 pc hpc qc hqc h_arg_2412 using hc
  let genus_height_bound_2 : Finset (MvPolynomial m.κ Alg_100) := m.χ.biUnion relation_witness_compatible
  have h_loc_20086 : ∀ t : genus_height_bound_2, ∃ x, LocalScaleSystem x = t.1 := by
    intro t
    obtain ⟨c, hc, htc⟩ := Finset.mem_biUnion.1 t.2
    exact hme_102 c hc htc
  choose matrix_lattice_of_coprime_level hxt using h_loc_20086
  refine ⟨genus_height_bound_2.card, fun j => matrix_lattice_of_coprime_level (genus_height_bound_2.equivFin.symm j), fun c hc => ?_⟩
  have hq' : qc c ∈ Submodule.span (MvPolynomial m.κ Alg_100) (genus_height_bound_2 : Set _) :=
    Submodule.span_mono (fun t ht => Finset.mem_biUnion.2 ⟨c, hc, ht⟩) (hqc c hc)
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hq'
  refine ⟨dot_product_ad_eq c, fun j => MvPolynomial.aeval m.z (f (genus_height_bound_2.equivFin.symm j).1), fun j => ?_, ?_⟩
  · exact (m.full _).2 (by rw [Algebra.adjoin_range_eq_range_aeval]; exact AlgHom.mem_range_self _ _)
  · have h1 := congrArg (MvPolynomial.aeval (R := Alg_100) m.z) (h_arg_2412 c hc)
    rw [map_add, RingHom.mem_ker.1 (hpc c hc), zero_add, ← hf, map_pow, MvPolynomial.aeval_monomial, map_one,
      one_mul, map_sum] at h1
    unfold CompatibleLevelOperators.PadicComplexRealization.compare_compatible_matrix_images
    rw [← h1, ← Finset.sum_coe_sort genus_height_bound_2, ← (genus_height_bound_2.equivFin.symm).sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, map_mul]
    refine congrArg₂ (· * ·) rfl ?_
    show MvPolynomial.aeval m.z (genus_height_bound_2.equivFin.symm j).1 = u (matrix_lattice_of_coprime_level (genus_height_bound_2.equivFin.symm j))
    rw [← hPx, hxt]

theorem convex_chart_mem_level_group (m : T.PadicComplexRealization) {n : ℕ} (a : ArithmeticConvexChart m n) : a.u ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ := by
  obtain ⟨-, c, -, u', hu, hsub⟩ := a.hu
  have nonvanishing_on_closed_ball_of_frequently : Subring.closure (algebraMap Alg_100 T.R '' (a.cs : Set Alg_100) ∪ Set.range m.z) ≤
      (Algebra.adjoin Alg_100 (Set.range m.z)).toSubring :=
    (Subring.closure_le).2 (by
      rintro y (⟨q, -, rfl⟩ | ⟨i, rfl⟩)
      · exact Subalgebra.algebraMap_mem _ q
      · exact Algebra.subset_adjoin ⟨i, rfl⟩)
  have hu' : u' ∈ Algebra.adjoin Alg_100 (Set.range m.z) := nonvanishing_on_closed_ball_of_frequently (hsub (Set.mem_insert _ _))
  have blo_104 : m.J a.I ∈ Algebra.adjoin Alg_100 (Set.range m.z) := nonvanishing_on_closed_ball_of_frequently (hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hz : ∀ i, m.z i ∈ Algebra.adjoin Alg_100 (Set.range m.z) := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  have h_monic_17 : m.compare_compatible_matrix_images c ∈ Algebra.adjoin Alg_100 (Set.range m.z) := by
    unfold CompatibleLevelOperators.PadicComplexRealization.compare_compatible_matrix_images; rw [Finsupp.prod]
    exact Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hz i) _
  rw [hu]
  exact (m.full _).2 (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hz _) blo_104) h_monic_17) hu')

theorem le_local_bound_of_eval_ne_zero (m : T.PadicComplexRealization) {n : ℕ} (a : ArithmeticConvexChart m n) (x : T.X) (hx : T.ev x a.u ≠ 0)
    (h_loc_8439 : T.ev x (m.z (a.I 0)) ≠ 0) : a.A ≤ point_subring T m.Γ x := by
  have int_109 := inclusion_ne_zero_of_eval_ne_zero_1 h_loc_8439
  have hfz : ∀ i, m.z i ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ := fun i γ hγ => subgroup_fixes_coordinates m hγ i
  have h_lt_573 : T.ideal_tuple_condition a.e (m.z (a.I 0) ^ a.e) := by have h := ideal_tuple_condition_pow_2 (m.map_zeta_ratio_inv_action (a.I 0)) a.e; rwa [one_mul] at h
  have h_mem_1227 : (insert (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u) ((fun q => T.ι (algebraMap Alg_100 T.R q)) '' (a.cs : Set Alg_100) ∪
      Set.range fun i => T.ι (m.z i) / T.ι (m.z (a.I 0)))) ⊆ ((point_subring T m.Γ x).map T.φ : Set T.Ω) := by
    rintro y (rfl | ⟨q, -, rfl⟩ | ⟨i, rfl⟩)
    · obtain ⟨V, hV⟩ := RingHom.mem_range.1 ((T.mem_range_iff_exists_quotient (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u)).2
        ⟨a.e, _, a.u, h_lt_573, a.hu.1, by rw [map_pow]⟩)
      refine Subring.mem_map.2 ⟨V, ⟨T.ev x (m.z (a.I 0) ^ a.e) / T.ev x a.u, a.e, m.z (a.I 0) ^ a.e,
        pow_mem_torsion_subring (hfz _) _, a.u, convex_chart_mem_level_group m a, h_lt_573, a.hu.1, hx, ?_, div_mul_cancel₀ _ hx⟩, hV⟩
      rw [hV, div_mul_cancel₀ _ (inclusion_ne_zero_of_eval_ne_zero_1 hx), map_pow]
    · exact Subring.mem_map.2 ⟨algebraic_number_hom T q, ⟨T.ev x (algebraMap Alg_100 T.R q), 0, algebraMap Alg_100 T.R q,
        fun γ _ => AlgEquiv.commutes _ _, 1, one_mem_fixed_1, ideal_tuple_condition_constant q, ideal_tuple_zero_one, by simp,
        by rw [map_algebraic_constant, map_one, mul_one], by rw [map_one, mul_one]⟩, map_algebraic_constant q⟩
    · exact Subring.mem_map.2 ⟨differential_span_entry_1 m (a.I 0) i, ⟨T.ev x (m.z i) / T.ev x (m.z (a.I 0)), 1, m.z i, hfz i,
        m.z (a.I 0), hfz _, m.map_zeta_ratio_inv_action i, m.map_zeta_ratio_inv_action _, h_loc_8439, by rw [map_coordinate_ratio_1, div_mul_cancel₀ _ int_109], div_mul_cancel₀ _ h_loc_8439⟩,
        map_coordinate_ratio_1 m (a.I 0) i⟩
  intro f hf
  have h1 : T.φ f ∈ a.A.map T.φ := Subring.mem_map.2 ⟨f, hf, rfl⟩
  rw [a.hA] at h1
  obtain ⟨b, hb, hbf⟩ := Subring.mem_map.1 ((Subring.closure_le.2 h_mem_1227) h1)
  rwa [← T.φ.injective hbf]

theorem exists_etale_solution_4 (m : T.PadicComplexRealization) {n : ℕ} (a : ArithmeticConvexChart m n) (x : T.X) (hx : T.ev x a.u ≠ 0) : ∃ ε, a.EtaleSolution x ε := by
  have h_loc_8439 : T.ev x (m.z (a.I 0)) ≠ 0 := by
    obtain ⟨-, c, -, u', hu, -⟩ := a.hu
    rw [hu, map_mul, map_mul, map_mul] at hx
    exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
  have h_loc_18930 := le_local_bound_of_eval_ne_zero m a x hx h_loc_8439
  exact ⟨(evaluation_hom T m.Γ x).comp (Subring.inclusion h_loc_18930), hx, fun f => chosen_value_spec_1 (Subring.inclusion h_loc_18930 f)⟩

theorem chart_algebra_finite_type (m : T.PadicComplexRealization) {n : ℕ} (a : ArithmeticConvexChart m n) : Algebra.FiniteType ℤ a.A := by
  classical
  have hfin : (insert (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u) ((fun q => T.ι (algebraMap Alg_100 T.R q)) '' (a.cs : Set Alg_100) ∪
      Set.range fun i => T.ι (m.z i) / T.ι (m.z (a.I 0)))).Finite :=
    ((a.cs.finite_toSet.image _).union (Set.finite_range _)).insert _
  have hgr : ∀ y : (insert (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u) ((fun q => T.ι (algebraMap Alg_100 T.R q)) '' (a.cs : Set Alg_100) ∪
      Set.range fun i => T.ι (m.z i) / T.ι (m.z (a.I 0))) : Set T.Ω), ∃ b : a.A, T.φ b = y.1 := fun y => by
    have h1 : y.1 ∈ a.A.map T.φ := by rw [a.hA]; exact Subring.subset_closure y.2
    obtain ⟨b, hb, hby⟩ := Subring.mem_map.1 h1
    exact ⟨⟨b, hb⟩, hby⟩
  choose g hg using hgr
  haveI := hfin.to_subtype
  refine ⟨⟨(Set.finite_range g).toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset]
  refine eq_top_iff.2 fun f _ => ?_
  have h1 : T.φ f ∈ a.A.map T.φ := Subring.mem_map.2 ⟨f, f.2, rfl⟩
  rw [a.hA] at h1
  have h2 := (Subring.closure_le (t := (Algebra.adjoin ℤ (Set.range g)).toSubring.map (T.φ.comp a.A.subtype))).2
    (fun y hy => Subring.mem_map.2 ⟨g ⟨y, hy⟩, Algebra.subset_adjoin ⟨⟨y, hy⟩, rfl⟩, hg ⟨y, hy⟩⟩) h1
  obtain ⟨b, hb, hbf⟩ := Subring.mem_map.1 h2
  have h_loc_14837 : b = f := Subtype.ext (T.φ.injective hbf)
  rw [← h_loc_14837]
  exact hb

theorem exists_extend_ring_hom_complex {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    (hinj : Function.Injective (algebraMap R S)) (ε : R →+* ℂ) : ∃ η : S →+* ℂ, ∀ r, η (algebraMap R S r) = ε r := by
  haveI : (RingHom.ker ε).IsPrime := RingHom.ker_isPrime ε
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := S) (RingHom.ker ε) ⊥ (by
    intro r hr
    rw [Ideal.under, Ideal.mem_comap, Ideal.mem_bot] at hr
    rw [hinj (hr.trans (map_zero _).symm)]
    exact Ideal.zero_mem _)
  have h_loc_22153 : Q.comap (algebraMap R S) = RingHom.ker ε := hQP
  let h_le_2882 : R ⧸ Q.comap (algebraMap R S) →+* ℂ :=
    Ideal.Quotient.lift _ ε (fun r hr => by rw [h_loc_22153] at hr; exact hr)
  have h_le_5051 : Function.Injective h_le_2882 :=
    RingHom.lift_injective_of_ker_le_ideal _ _ (by rw [h_loc_22153])
  letI : Algebra (R ⧸ Q.comap (algebraMap R S)) ℂ := h_le_2882.toAlgebra
  haveI : (Q.comap (algebraMap R S)).IsPrime := Ideal.comap_isPrime _ _
  haveI : Module.IsTorsionFree (R ⧸ Q.comap (algebraMap R S)) ℂ :=
    Module.isTorsionFree_iff_algebraMap_injective.2 h_le_5051
  haveI : Module.IsTorsionFree (R ⧸ Q.comap (algebraMap R S)) (S ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 Ideal.quotientMap_injective
  let g := IsAlgClosed.lift (R := R ⧸ Q.comap (algebraMap R S)) (S := S ⧸ Q) (M := ℂ)
  refine ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), fun r => ?_⟩
  have h1 : Ideal.Quotient.mk Q (algebraMap R S r) =
      algebraMap (R ⧸ Q.comap (algebraMap R S)) (S ⧸ Q) (Ideal.Quotient.mk _ r) := rfl
  rw [RingHom.comp_apply, h1, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, g.commutes]
  rfl

theorem exists_automorphism_retract_embedding (τ : Alg_100 →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, ∀ q : Alg_100, σ (τ q) = q := by
  have hmem : ∀ q : Alg_100, τ q ∈ Alg_100 := fun q => by
    have h1 : IsAlgebraic ℚ (q : ℂ) := (mem_algebraicClosure_iff.1 q.2)
    have h2 : IsAlgebraic ℚ q := (Algebra.IsAlgebraic.isAlgebraic q)
    exact mem_algebraicClosure_iff.2 (h2.algHom τ.toRatAlgHom)
  let pair_eq_code_of_equality : Alg_100 →+* Alg_100 :=
    { toFun := fun q => ⟨τ q, hmem q⟩, map_one' := Subtype.ext (map_one τ), map_mul' := fun a b => Subtype.ext (map_mul τ a b),
      map_zero' := Subtype.ext (map_zero τ), map_add' := fun a b => Subtype.ext (map_add τ a b) }
  let f : Alg_100 →ₐ[ℚ] Alg_100 := pair_eq_code_of_equality.toRatAlgHom
  have hf : ∀ q, ((f q : Alg_100) : ℂ) = τ q := fun q => rfl
  let τ' : Alg_100 ≃ₐ[ℚ] Alg_100 := AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis Alg_100 ℂ
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis (K := ℂ) _ hs
  let family_projection_1 : Algebra.adjoin Alg_100 (Set.range ((↑) : s → ℂ)) ≃+* Algebra.adjoin Alg_100 (Set.range ((↑) : s → ℂ)) :=
    hs.1.aevalEquiv.symm.toRingEquiv.trans
      ((MvPolynomial.mapEquiv s τ'.symm.toRingEquiv).trans hs.1.aevalEquiv.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ family_projection_1, fun q => ?_⟩
  have h1 : τ q = algebraMap (Algebra.adjoin Alg_100 (Set.range ((↑) : s → ℂ))) ℂ
      (algebraMap Alg_100 (Algebra.adjoin Alg_100 (Set.range ((↑) : s → ℂ))) (τ' q)) := by
    rw [← hf q]; rfl
  rw [h1, IsAlgClosure.equivOfEquiv_algebraMap]
  have h2 : family_projection_1 (algebraMap Alg_100 _ (τ' q)) = algebraMap Alg_100 (Algebra.adjoin Alg_100 (Set.range ((↑) : s → ℂ))) q := by
    simp only [family_projection_1, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes,
      MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    congr 1
    exact τ'.symm_apply_apply q
  rw [h2]; rfl


theorem exists_homogeneous_polynomial_repr (m : T.PadicComplexRealization) {j : ℕ} {f : T.R} (hf : f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ) (transformed_vector_eigenvalue : T.ideal_tuple_condition j f) :
    ∃ P : MvPolynomial m.κ Alg_100, P.IsHomogeneous j ∧ MvPolynomial.aeval m.z P = f := by
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial m.κ Alg_100, MvPolynomial.aeval m.z P = f := by
    have h1 : f ∈ (MvPolynomial.aeval (R := Alg_100) m.z).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (m.full f).1 hf
    exact (AlgHom.mem_range _).1 h1
  have hsum : f = ∑ i ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent i P) := by
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
  obtain ⟨h1, h2⟩ := components_eq_of_homogeneous_sum transformed_vector_eigenvalue (fun i => ideal_tuple_condition_aeval m (MvPolynomial.homogeneousComponent_isHomogeneous i P)) hsum
  refine ⟨MvPolynomial.homogeneousComponent j P, MvPolynomial.homogeneousComponent_isHomogeneous j P, ?_⟩
  by_cases hj : j ∈ Finset.range (P.totalDegree + 1)
  · have := h1 j hj
    rw [if_pos rfl] at this
    exact this
  · rw [h2 hj, MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    simpa [Finset.mem_range, not_lt] using hj

def normalized_coordinate_eval (m : T.PadicComplexRealization) (i0 : m.κ) : MvPolynomial m.κ Alg_100 →+* T.F :=
  MvPolynomial.eval₂Hom (algebraic_number_hom T) (fun l => differential_span_entry_1 m i0 l)

theorem map_dehomogenization (m : T.PadicComplexRealization) (i0 : m.κ) (h0 : T.ι (m.z i0) ≠ 0) {j : ℕ} {P : MvPolynomial m.κ Alg_100}
    (hP : P.IsHomogeneous j) : T.φ (normalized_coordinate_eval m i0 P) = T.ι (MvPolynomial.aeval m.z P) / T.ι (m.z i0) ^ j := by
  have hc : T.φ.comp (algebraic_number_hom T) = T.ι.comp (algebraMap Alg_100 T.R) := RingHom.ext fun q => map_algebraic_constant q
  have hu' : (T.φ ∘ fun l => differential_span_entry_1 m i0 l) = fun l => (T.ι (m.z i0))⁻¹ * (T.ι ∘ m.z) l :=
    funext fun l => by simp only [Function.comp, map_coordinate_ratio_1, div_eq_inv_mul]
  rw [normalized_coordinate_eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, hc, hu', eval_homogeneous_mul _ _ _ hP,
    MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left T.ι, inv_pow, inv_mul_eq_div]



theorem exists_compatible_complex_embeddings {F : Type} [Field F] (differential_coefficient_eval : Alg_100 →+* F) (A : Subring F) (ε : A →+* ℂ) :
    ∃ (S : Type) (_ : CommRing S) (ι : S →+* F) (j : A →+* S) (θ : S →+* ℂ) (σ : ℂ ≃+* ℂ),
      Function.Injective ι ∧ (∀ a, ι (j a) = a.1) ∧ (∀ a, θ (j a) = σ (ε a)) ∧
      ∀ q : Alg_100, IsIntegral ℤ q → ∃ s, ι s = differential_coefficient_eval q ∧ θ s = q := by
  classical
  let C : Set F := differential_coefficient_eval '' {q | IsIntegral ℤ q}
  let S0 : Subalgebra A F := Algebra.adjoin A C
  have h_mem_1497 : ∀ y ∈ C, IsIntegral A y := by
    rintro _ ⟨q, hq, rfl⟩
    have h1 : IsIntegral ℤ (differential_coefficient_eval q) := hq.map differential_coefficient_eval.toIntAlgHom
    exact h1.tower_top
  haveI : Algebra.IsIntegral A S0 := Algebra.IsIntegral.adjoin h_mem_1497
  have hinj : Function.Injective (algebraMap A S0) := fun a b h => by
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  obtain ⟨η, hη⟩ := exists_extend_ring_hom_complex (R := A) (S := S0) hinj ε
  let O := integralClosure ℤ Alg_100
  have hO : ∀ q : O, differential_coefficient_eval (algebraMap O Alg_100 q) ∈ S0 := fun q => Algebra.subset_adjoin ⟨q.1, q.2, rfl⟩
  let h_ne_zero_319 : O →+* S0 := (differential_coefficient_eval.comp (algebraMap O Alg_100)).codRestrict S0 hO
  let g : O →+* ℂ := η.comp h_ne_zero_319
  have hk : RingHom.ker g = ⊥ := Ideal.eq_bot_of_under_eq_bot (R := ℤ) (by
    ext n
    simp only [Ideal.under, Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_bot, eq_intCast, map_intCast,
      Int.cast_eq_zero])
  have hg : Function.Injective g := (RingHom.injective_iff_ker_eq_bot g).2 hk
  haveI : Algebra.IsAlgebraic ℤ Alg_100 := (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := Alg_100)).mpr inferInstance
  haveI : IsFractionRing O Alg_100 := integralClosure.isFractionRing_of_algebraic (A := ℤ) (L := Alg_100)
    (fun x hx => by rwa [eq_intCast, Int.cast_eq_zero] at hx)
  let τ : Alg_100 →+* ℂ := IsFractionRing.lift hg
  obtain ⟨σ, hσ⟩ := exists_automorphism_retract_embedding τ
  refine ⟨S0, inferInstance, S0.val.toRingHom, algebraMap A S0, σ.toRingHom.comp η, σ, Subtype.val_injective,
    fun a => rfl, fun a => by simp [hη], fun q hq => ⟨⟨differential_coefficient_eval q, Algebra.subset_adjoin ⟨q, hq, rfl⟩⟩, rfl, ?_⟩⟩
  have h1 : τ (algebraMap O Alg_100 ⟨q, hq⟩) = g ⟨q, hq⟩ := IsFractionRing.lift_algebraMap hg _
  have h2 : g ⟨q, hq⟩ = η ⟨differential_coefficient_eval q, Algebra.subset_adjoin ⟨q, hq, rfl⟩⟩ := rfl
  show σ (η _) = _
  rw [← h2, ← h1]
  exact hσ q

theorem algebraic_numbers_algebraic_over_int : Algebra.IsAlgebraic ℤ Alg_100 :=
  (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := Alg_100)).mpr inferInstance

theorem embedding_agrees_on_algebraic_scalar {F S : Type} [Field F] [CommRing S] (differential_coefficient_eval : Alg_100 →+* F) (ι : S →+* F) (θ : S →+* ℂ)
    (hι : Function.Injective ι) (hint : ∀ q : Alg_100, IsIntegral ℤ q → ∃ s, ι s = differential_coefficient_eval q ∧ θ s = q)
    (q : Alg_100) (s : S) (hs : ι s = differential_coefficient_eval q) : θ s = q := by
  haveI := algebraic_numbers_algebraic_over_int
  obtain ⟨y, hy, polynomial_descent_of_dehomogenization⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) q).exists_integral_multiple
  obtain ⟨s', hs', h_loc_10794⟩ := hint _ polynomial_descent_of_dehomogenization
  have h1 : ι ((y : S) * s) = ι s' := by rw [map_mul, map_intCast, hs, hs', zsmul_eq_mul, map_mul, map_intCast]
  have h2 := congrArg θ (hι h1)
  rw [map_mul, map_intCast, h_loc_10794, zsmul_eq_mul] at h2
  have h3 : (((y : Alg_100) * q : Alg_100) : ℂ) = (y : ℂ) * (q : ℂ) := by push_cast; rfl
  rw [h3] at h2
  exact mul_left_cancel₀ (Int.cast_ne_zero.2 hy) h2

theorem exists_polynomial_eval_lift {F S κ : Type} [Field F] [CommRing S] [Fintype κ] (differential_coefficient_eval : Alg_100 →+* F) (ι : S →+* F) (θ : S →+* ℂ)
    (hint : ∀ q : Alg_100, IsIntegral ℤ q → ∃ s, ι s = differential_coefficient_eval q ∧ θ s = q) (u : κ → S) (P : MvPolynomial κ Alg_100) :
    ∃ N : ℤ, N ≠ 0 ∧ ∃ s : S, ι s = N * MvPolynomial.eval₂ differential_coefficient_eval (ι ∘ u) P ∧
      θ s = N * MvPolynomial.aeval (θ ∘ u) P := by
  classical
  haveI := algebraic_numbers_algebraic_over_int
  obtain ⟨N, hN, h_loc_11437⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (P.support.image fun c => P.coeff c)
  choose! sf h_mem_508 h_arg_3194 using hint
  refine ⟨N, hN, ∑ c ∈ P.support, sf (N • P.coeff c) * ∏ l, u l ^ c l, ?_, ?_⟩
  · rw [MvPolynomial.eval₂_eq', Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hi := h_loc_11437 _ (Finset.mem_image_of_mem _ hc)
    rw [map_mul, h_mem_508 _ hi]
    simp only [map_prod, map_pow, zsmul_eq_mul, map_mul, map_intCast, Function.comp_apply]
    ring
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hi := h_loc_11437 _ (Finset.mem_image_of_mem _ hc)
    have h3 : ((N • P.coeff c : Alg_100) : ℂ) = (N : ℂ) * algebraMap Alg_100 ℂ (P.coeff c) := by
      rw [zsmul_eq_mul]; push_cast; rfl
    rw [map_mul, h_arg_3194 _ hi, h3]
    simp only [map_prod, map_pow, Function.comp_apply]
    ring


theorem chart_hom_ext (m : T.PadicComplexRealization) {n : ℕ} (a : ArithmeticConvexChart m n) (f1 f2 : a.A →+* ℂ)
    (hV : ∀ b : a.A, T.φ b = T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u → f1 b = f2 b)
    (hc : ∀ q ∈ a.cs, ∀ b : a.A, T.φ b = T.ι (algebraMap Alg_100 T.R q) → f1 b = f2 b)
    (hz : ∀ i, ∀ b : a.A, T.φ b = T.ι (m.z i) / T.ι (m.z (a.I 0)) → f1 b = f2 b) : f1 = f2 := by
  have h_mem_1227 : (insert (T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u) ((fun q => T.ι (algebraMap Alg_100 T.R q)) '' (a.cs : Set Alg_100) ∪
      Set.range fun i => T.ι (m.z i) / T.ι (m.z (a.I 0)))) ⊆
      (((f1.eqLocus f2).map (T.φ.comp a.A.subtype) : Subring T.Ω) : Set T.Ω) := by
    intro y hy
    have h1 : y ∈ a.A.map T.φ := by rw [a.hA]; exact Subring.subset_closure hy
    obtain ⟨b, hb, hby⟩ := Subring.mem_map.1 h1
    refine Subring.mem_map.2 ⟨⟨b, hb⟩, ?_, hby⟩
    show f1 ⟨b, hb⟩ = f2 ⟨b, hb⟩
    rcases hy with rfl | ⟨q, hq, rfl⟩ | ⟨i, rfl⟩
    · exact hV _ hby
    · exact hc q hq _ hby
    · exact hz i _ hby
  ext f
  have h1 : T.φ f.1 ∈ a.A.map T.φ := Subring.mem_map.2 ⟨f.1, f.2, rfl⟩
  rw [a.hA] at h1
  obtain ⟨b, hb, hbf⟩ := Subring.mem_map.1 ((Subring.closure_le.2 h_mem_1227) h1)
  have h_loc_14837 : b = f := Subtype.ext (T.φ.injective hbf)
  rw [← h_loc_14837]
  exact hb

theorem exists_etale_solution_of_hom (m : T.PadicComplexRealization) {n : ℕ} (a : ArithmeticConvexChart m n) (hu0 : a.u ≠ 0) (ε : a.A →+* ℂ) :
    ∃ (σ : ℂ ≃+* ℂ) (x : T.X), a.EtaleSolution x (σ.toRingHom.comp ε) := by
  classical
  obtain ⟨S, _, ι, j, θ, σ, hι, h_ne_zero_526, h_loc_16978, hint⟩ := exists_compatible_complex_embeddings (algebraic_number_hom T) a.A ε
  have hcst := embedding_agrees_on_algebraic_scalar (algebraic_number_hom T) ι θ hι hint
  obtain ⟨h_loc_5603, c, hc, u', hu, hsub⟩ := a.hu
  have h_ne_zero_330 : m.z (a.I 0) ≠ 0 := by
    intro h; apply hu0; rw [hu, h, zero_mul, zero_mul, zero_mul]
  have int_109 : T.ι (m.z (a.I 0)) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 h_ne_zero_330
  have hU : T.ι a.u ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hu0
  have hul : ∀ l, differential_span_entry_1 m (a.I 0) l ∈ a.A := fun l => by
    have h1 : T.ι (m.z l) / T.ι (m.z (a.I 0)) ∈ a.A.map T.φ := by
      rw [a.hA]; exact Subring.subset_closure (Set.mem_insert_of_mem _ (Or.inr ⟨l, rfl⟩))
    obtain ⟨b, hb, hbe⟩ := Subring.mem_map.1 h1
    rwa [← T.φ.injective (hbe.trans (map_coordinate_ratio_1 m (a.I 0) l).symm)]
  let uS : m.κ → S := fun l => j ⟨differential_span_entry_1 m (a.I 0) l, hul l⟩
  let W : m.κ → ℂ := θ ∘ uS
  have h_loc_9714 : (ι ∘ uS) = fun l => differential_span_entry_1 m (a.I 0) l := funext fun l => h_ne_zero_526 _
  have com_102 : ∀ P, ∃ N : ℤ, N ≠ 0 ∧ ∃ s : S, ι s = N * normalized_coordinate_eval m (a.I 0) P ∧ θ s = N * MvPolynomial.aeval W P := by
    intro P
    obtain ⟨N, hN, s, h1, h2⟩ := exists_polynomial_eval_lift (algebraic_number_hom T) ι θ hint uS P
    exact ⟨N, hN, s, by rw [h1, h_loc_9714]; rfl, h2⟩
  have house_zero_2 : ∀ P, normalized_coordinate_eval m (a.I 0) P = 0 → MvPolynomial.aeval W P = 0 := by
    intro P hP
    obtain ⟨N, hN, s, h1, h2⟩ := com_102 P
    rw [hP, mul_zero, ← map_zero ι] at h1
    rw [hι h1, map_zero] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (Int.cast_ne_zero.2 hN)
  have hrel : ∀ P : MvPolynomial m.κ Alg_100, MvPolynomial.aeval m.z P = 0 → MvPolynomial.aeval W P = 0 := by
    intro P hP
    have hsum : (0 : T.R) = ∑ i ∈ Finset.range (P.totalDegree + 1),
        MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent i P) := by
      rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
    obtain ⟨h1, -⟩ := components_eq_of_homogeneous_sum (ideal_tuple_zero_1 0)
      (fun i => ideal_tuple_condition_aeval m (MvPolynomial.homogeneousComponent_isHomogeneous i P)) hsum
    rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
    refine Finset.sum_eq_zero fun i hi => house_zero_2 _ ?_
    have h2 := h1 i hi
    rw [ite_self] at h2
    apply T.φ.injective
    rw [map_dehomogenization m (a.I 0) int_109 (MvPolynomial.homogeneousComponent_isHomogeneous i P), h2, map_zero, zero_div, map_zero]
  obtain ⟨period_lattice, hPe, h_arg_6471⟩ := exists_homogeneous_polynomial_repr m (convex_chart_mem_level_group m a) h_loc_5603
  obtain ⟨V, h_le_2823, h_arg_10611⟩ : ∃ V ∈ a.A, T.φ V = T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u := by
    have h1 : T.ι (m.z (a.I 0)) ^ a.e / T.ι a.u ∈ a.A.map T.φ := by
      rw [a.hA]; exact Subring.subset_closure (Set.mem_insert _ _)
    obtain ⟨b, hb, hbe⟩ := Subring.mem_map.1 h1
    exact ⟨b, hb, hbe⟩
  have h_loc_13166 : V * normalized_coordinate_eval m (a.I 0) period_lattice = 1 := T.φ.injective (by
    rw [map_mul, h_arg_10611, map_dehomogenization m (a.I 0) int_109 hPe, h_arg_6471, map_one]
    field_simp)
  have h_loc_16717 : θ (j ⟨V, h_le_2823⟩) * MvPolynomial.aeval W period_lattice = 1 := by
    obtain ⟨N, hN, s, h1, h2⟩ := com_102 period_lattice
    have h3 : ι (j ⟨V, h_le_2823⟩ * s) = ι (N : S) := by
      rw [map_mul, h_ne_zero_526, h1, map_intCast]
      show V * ((N : T.F) * normalized_coordinate_eval m (a.I 0) period_lattice) = N
      rw [mul_left_comm, h_loc_13166, mul_one]
    have h4 := congrArg θ (hι h3)
    rw [map_mul, h2, map_intCast, mul_left_comm] at h4
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 hN) (h4.trans (mul_one _).symm)
  have h_le_2415 : MvPolynomial.aeval W period_lattice ≠ 0 := right_ne_zero_of_mul_eq_one h_loc_16717
  have nonvanishing_on_closed_ball_of_frequently : Subring.closure (algebraMap Alg_100 T.R '' (a.cs : Set Alg_100) ∪ Set.range m.z) ≤
      (Algebra.adjoin Alg_100 (Set.range m.z)).toSubring :=
    (Subring.closure_le).2 (by
      rintro y (⟨q, -, rfl⟩ | ⟨i, rfl⟩)
      · exact Subalgebra.algebraMap_mem _ q
      · exact Algebra.subset_adjoin ⟨i, rfl⟩)
  have exists_mvpolynomial_of_bivariate : ∀ y ∈ Algebra.adjoin Alg_100 (Set.range m.z), ∃ Q : MvPolynomial m.κ Alg_100, MvPolynomial.aeval m.z Q = y := by
    intro y hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    exact (AlgHom.mem_range _).1 hy
  obtain ⟨has_maximal_galois_displacement, h_loc_3705⟩ := exists_mvpolynomial_of_bivariate _ (nonvanishing_on_closed_ball_of_frequently (hsub (Set.mem_insert _ _)))
  obtain ⟨weighted_value_condition, h_le_3344⟩ := exists_mvpolynomial_of_bivariate _ (nonvanishing_on_closed_ball_of_frequently (hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have h_loc_14659 : MvPolynomial.aeval m.z (MvPolynomial.X (a.I 0) * weighted_value_condition * MvPolynomial.monomial c 1 * has_maximal_galois_displacement) = a.u := by
    rw [hu, map_mul, map_mul, map_mul, MvPolynomial.aeval_X, h_loc_3705, h_le_3344, MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl
  have h_le_1045 : MvPolynomial.aeval W (MvPolynomial.X (a.I 0) * weighted_value_condition * MvPolynomial.monomial c 1 * has_maximal_galois_displacement) =
      MvPolynomial.aeval W period_lattice := by
    have h1 := hrel (MvPolynomial.X (a.I 0) * weighted_value_condition * MvPolynomial.monomial c 1 * has_maximal_galois_displacement - period_lattice)
      (by rw [map_sub, h_loc_14659, h_arg_6471, sub_self])
    rwa [map_sub, sub_eq_zero] at h1
  have h_monic_17 : ∀ i ∈ c.support, W i ≠ 0 := by
    have h1 := h_le_1045 ▸ h_le_2415
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_monomial, map_one, one_mul] at h1
    have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
    intro i hi h
    rw [Finsupp.prod_ne_zero_iff] at h2
    exact h2 i hi (by rw [h, zero_pow (Finsupp.mem_support_iff.1 hi)])
  obtain ⟨x, hx⟩ := (m.homogeneous_system_of_integral_extension W).2 ⟨⟨c, hc, h_monic_17⟩, hrel⟩
  have h_loc_11066 : ∀ P, T.ev x (MvPolynomial.aeval m.z P) = MvPolynomial.aeval W P := fun P => by
    rw [ev_aeval_eq_aeval_ev, hx]
  have hxu : T.ev x a.u ≠ 0 := by rw [← h_arg_6471, h_loc_11066]; exact h_le_2415
  have hWx : ∀ i, W i = T.ev x (m.z i) := fun i => congrFun hx i
  have h_ne_zero_699 : W (a.I 0) = 1 := by
    have h1 : differential_span_entry_1 m (a.I 0) (a.I 0) = 1 := T.φ.injective (by rw [map_coordinate_ratio_1, div_self int_109, map_one])
    have h2 : (⟨differential_span_entry_1 m (a.I 0) (a.I 0), hul _⟩ : a.A) = 1 := Subtype.ext h1
    show θ (j ⟨_, hul _⟩) = 1
    rw [h2, map_one, map_one]
  have hx0 : T.ev x (m.z (a.I 0)) = 1 := by rw [← hWx, h_ne_zero_699]
  have h_loc_8439 : T.ev x (m.z (a.I 0)) ≠ 0 := by rw [hx0]; exact one_ne_zero
  have h_loc_18930 := le_local_bound_of_eval_ne_zero m a x hxu h_loc_8439
  have hfz : ∀ i, m.z i ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ := fun i γ hγ => subgroup_fixes_coordinates m hγ i
  have key : ∀ b : a.A, Val m.Γ x b.1 (σ (ε b)) →
      ((evaluation_hom T m.Γ x).comp (Subring.inclusion h_loc_18930)) b = (σ.toRingHom.comp ε) b :=
    fun b hb => valuation_unique (chosen_value_spec_1 (Subring.inclusion h_loc_18930 b)) hb
  have heq : (evaluation_hom T m.Γ x).comp (Subring.inclusion h_loc_18930) = σ.toRingHom.comp ε := by
    refine chart_hom_ext m a _ _ (fun b hb => key b ?_) (fun q hq b hb => key b ?_) (fun i b hb => key b ?_)
    · have h_mem_1614 : b = ⟨V, h_le_2823⟩ := Subtype.ext (T.φ.injective (hb.trans h_arg_10611.symm))
      have h_lt_573 : T.ideal_tuple_condition a.e (m.z (a.I 0) ^ a.e) := by have h := ideal_tuple_condition_pow_2 (m.map_zeta_ratio_inv_action (a.I 0)) a.e; rwa [one_mul] at h
      refine ⟨a.e, _, pow_mem_torsion_subring (hfz _) _, a.u, convex_chart_mem_level_group m a, h_lt_573, h_loc_5603, hxu, ?_, ?_⟩
      · rw [hb, div_mul_cancel₀ _ hU, map_pow]
      · rw [← h_loc_16978, h_mem_1614, ← h_arg_6471, h_loc_11066, h_loc_16717, map_pow, hx0, one_pow]
    · have hbq : b.1 = algebraic_number_hom T q := T.φ.injective (hb.trans (map_algebraic_constant q).symm)
      have hθ : θ (j b) = q := hcst q (j b) (by rw [h_ne_zero_526]; exact hbq)
      refine ⟨0, algebraMap Alg_100 T.R q, fun γ _ => AlgEquiv.commutes _ _, 1, one_mem_fixed_1, ideal_tuple_condition_constant q, ideal_tuple_zero_one,
        by rw [map_one]; exact one_ne_zero, by rw [hb, map_one, mul_one], ?_⟩
      rw [← h_loc_16978, hθ, map_one, mul_one, AlgHom.commutes]
      rfl
    · have hbu : b = ⟨differential_span_entry_1 m (a.I 0) i, hul i⟩ :=
        Subtype.ext (T.φ.injective (hb.trans (map_coordinate_ratio_1 m (a.I 0) i).symm))
      refine ⟨1, m.z i, hfz i, m.z (a.I 0), hfz _, m.map_zeta_ratio_inv_action i, m.map_zeta_ratio_inv_action _, h_loc_8439, by rw [hb, div_mul_cancel₀ _ int_109], ?_⟩
      rw [← h_loc_16978, hbu, hx0, mul_one]
      exact hWx i
  refine ⟨σ, x, hxu, fun f => ?_⟩
  have h := RingHom.congr_fun heq f
  rw [← h]
  exact chosen_value_spec_1 (Subring.inclusion h_loc_18930 f)

end h_arg_13465

theorem intermediate_polynomial : etale_solution_specialization_lift := fun T m n =>
  ⟨fun a => ⟨chart_algebra_finite_type m a, exists_etale_solution_4 m a, fun hu0 ε => exists_etale_solution_of_hom m a hu0 ε⟩, fun u hu => exists_power_linear_combination m u hu⟩

end finite_scale_index.valuation_matrix_subring
