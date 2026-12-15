import Mathlib
import P.AffineRelationSystem_M94191

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring

open valuation_polynomial_data_1 (CompatibleLevelOperators Alg_100 SurjectiveParabolicLieEndomorphism)

section h_arg_13219
variable {T : CompatibleLevelOperators}

theorem weight_iff_eval_smul {j : ℕ} {f : T.R} : T.ideal_tuple_condition j f ↔ ∀ (s : ℂˣ) x, T.ev (s • x) f = s.1 ^ j * T.ev x f := Iff.rfl

theorem zero_satisfies_ideal_tuple (j : ℕ) : T.ideal_tuple_condition j 0 := weight_iff_eval_smul.2 fun s x => by simp

theorem ideal_tuple_zero_one_1 : T.ideal_tuple_condition 0 1 := weight_iff_eval_smul.2 fun s x => by simp

theorem algebra_map_mem_level_zero_1 (q : Alg_100) : T.ideal_tuple_condition 0 (algebraMap Alg_100 T.R q) := weight_iff_eval_smul.2 fun s x => by simp

theorem homogeneous_mul {i j : ℕ} {f g : T.R} (hf : T.ideal_tuple_condition i f) (hg : T.ideal_tuple_condition j g) : T.ideal_tuple_condition (i + j) (f * g) :=
  weight_iff_eval_smul.2 fun s x => by rw [map_mul, map_mul, weight_iff_eval_smul.1 hf s x, weight_iff_eval_smul.1 hg s x, pow_add]; ring

theorem ideal_tuple_condition_add {j : ℕ} {f g : T.R} (hf : T.ideal_tuple_condition j f) (hg : T.ideal_tuple_condition j g) : T.ideal_tuple_condition j (f + g) :=
  weight_iff_eval_smul.2 fun s x => by rw [map_add, map_add, weight_iff_eval_smul.1 hf s x, weight_iff_eval_smul.1 hg s x]; ring

theorem ideal_tuple_condition_neg {j : ℕ} {f : T.R} (hf : T.ideal_tuple_condition j f) : T.ideal_tuple_condition j (-f) :=
  weight_iff_eval_smul.2 fun s x => by rw [map_neg, map_neg, weight_iff_eval_smul.1 hf s x]; ring

theorem ideal_tuple_condition_pow_1 {j : ℕ} {f : T.R} (hf : T.ideal_tuple_condition j f) (n : ℕ) : T.ideal_tuple_condition (j * n) (f ^ n) := by
  induction n with
  | zero => simpa using (ideal_tuple_zero_one_1 (T := T))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact homogeneous_mul ih hf

theorem zero_of_vanishing_everywhere {f : T.R} (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn Alg_100 id ({f} : Set T.R) := (linearIndepOn_singleton_iff Alg_100).2 hf
  have h3 := (linearIndepOn_singleton_iff ℂ).1 (T.ind _ h1)
  exact h3 (funext h)

theorem coeff_eq_single_of_eval_eq_monomial (N l : ℕ) (c : ℕ → ℂ) (A : ℂ)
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

theorem summands_eq_single {N j : ℕ} {f : T.R} {g : ℕ → T.R} (hf : T.ideal_tuple_condition j f) (hg : ∀ i, T.ideal_tuple_condition i (g i))
    (h : f = ∑ i ∈ Finset.range N, g i) :
    (∀ i ∈ Finset.range N, g i = if i = j then f else 0) ∧ (j ∉ Finset.range N → f = 0) := by
  have key : ∀ x, (∀ i ∈ Finset.range N, T.ev x (g i) = if i = j then T.ev x f else 0) ∧
      (j ∉ Finset.range N → T.ev x f = 0) := by
    intro x
    apply coeff_eq_single_of_eval_eq_monomial N j (fun i => T.ev x (g i)) (T.ev x f)
    intro s hs
    have e := weight_iff_eval_smul.1 hf (Units.mk0 s hs) x
    rw [Units.val_mk0] at e
    calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (g i)
        = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (g i) := Finset.sum_congr rfl fun i _ => by
          rw [weight_iff_eval_smul.1 (hg i) (Units.mk0 s hs) x, Units.val_mk0]
      _ = T.ev (Units.mk0 s hs • x) f := by rw [h, map_sum]
      _ = s ^ j * T.ev x f := e
  refine ⟨fun i hi => ?_, fun hj => zero_of_vanishing_everywhere fun x => (key x).2 hj⟩
  by_cases hij : i = j
  · rw [if_pos hij]
    apply sub_eq_zero.1
    apply zero_of_vanishing_everywhere; intro x
    rw [map_sub, (key x).1 i hi, if_pos hij, sub_self]
  · rw [if_neg hij]
    apply zero_of_vanishing_everywhere; intro x
    rw [(key x).1 i hi, if_neg hij]

theorem ideal_tuple_cancel_right {j l : ℕ} {a g : T.R} (hg0 : g ≠ 0) (hg : T.ideal_tuple_condition j g) (h_le_4758 : T.ideal_tuple_condition (l + j) (a * g)) : T.ideal_tuple_condition l a := by
  obtain ⟨N, c, hc, ha⟩ := T.transfer_invariant_valuation_predicate a
  have house_zero_2 : ∀ i ∈ Finset.range N, i ≠ l → c i = 0 := by
    intro i hi intermediate_valuation_condition_holds_2
    have hm : c i * g = 0 := by
      apply zero_of_vanishing_everywhere; intro x
      rw [map_mul]
      by_cases hgx : T.ev x g = 0
      · rw [hgx, mul_zero]
      · have hp := (coeff_eq_single_of_eval_eq_monomial N l (fun i => T.ev x (c i)) (T.ev x a) ?_).1 i hi
        · have hp' : T.ev x (c i) = if i = l then T.ev x a else 0 := hp
          rw [hp', if_neg intermediate_valuation_condition_holds_2, zero_mul]
        · intro s hs
          have e1 := weight_iff_eval_smul.1 h_le_4758 (Units.mk0 s hs) x
          have e2 := weight_iff_eval_smul.1 hg (Units.mk0 s hs) x
          rw [Units.val_mk0] at e1 e2
          have spe_100 : T.ev (Units.mk0 s hs • x) a = s ^ l * T.ev x a := by
            rw [map_mul, e2, map_mul, pow_add] at e1
            have hsj : s ^ j * T.ev x g ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) hgx
            apply mul_right_cancel₀ hsj
            rw [e1]; ring
          calc ∑ i ∈ Finset.range N, s ^ i * T.ev x (c i)
              = ∑ i ∈ Finset.range N, T.ev (Units.mk0 s hs • x) (c i) := Finset.sum_congr rfl fun i _ => by
                rw [weight_iff_eval_smul.1 (hc i) (Units.mk0 s hs) x, Units.val_mk0]
            _ = T.ev (Units.mk0 s hs • x) a := by rw [← map_sum, ← ha]
            _ = s ^ l * T.ev x a := spe_100
    exact (mul_eq_zero.1 hm).resolve_right hg0
  by_cases hl : l ∈ Finset.range N
  · rw [ha, Finset.sum_eq_single_of_mem l hl (fun i hi intermediate_valuation_condition_holds_2 => house_zero_2 i hi intermediate_valuation_condition_holds_2)]
    exact hc l
  · rw [ha, Finset.sum_eq_zero (fun i hi => house_zero_2 i hi (fun h => hl (h ▸ hi)))]
    exact zero_satisfies_ideal_tuple l

theorem fixed_torsion_mul_mem {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.exists_base_coordinates_of_galois_stable_line A) (hg : g ∈ T.exists_base_coordinates_of_galois_stable_line A) : f * g ∈ T.exists_base_coordinates_of_galois_stable_line A :=
  fun γ hγ => by rw [map_mul, hf γ hγ, hg γ hγ]
theorem add_mem_invariant_ring {A : Subgroup T.G} {f g : T.R} (hf : f ∈ T.exists_base_coordinates_of_galois_stable_line A) (hg : g ∈ T.exists_base_coordinates_of_galois_stable_line A) : f + g ∈ T.exists_base_coordinates_of_galois_stable_line A :=
  fun γ hγ => by rw [map_add, hf γ hγ, hg γ hγ]
theorem neg_mem_invariant_ring {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.exists_base_coordinates_of_galois_stable_line A) : -f ∈ T.exists_base_coordinates_of_galois_stable_line A :=
  fun γ hγ => by rw [map_neg, hf γ hγ]
theorem one_mem_fixed_subring {A : Subgroup T.G} : (1 : T.R) ∈ T.exists_base_coordinates_of_galois_stable_line A := fun γ _ => map_one _
theorem zero_mem_invariant_ring {A : Subgroup T.G} : (0 : T.R) ∈ T.exists_base_coordinates_of_galois_stable_line A := fun γ _ => map_zero _
theorem pow_mem_fixed_torsion {A : Subgroup T.G} {f : T.R} (hf : f ∈ T.exists_base_coordinates_of_galois_stable_line A) (n : ℕ) : f ^ n ∈ T.exists_base_coordinates_of_galois_stable_line A :=
  fun γ hγ => by rw [map_pow, hf γ hγ]
theorem mem_fixed_space_bot (f : T.R) : f ∈ T.exists_base_coordinates_of_galois_stable_line ⊥ := fun γ hγ => by
  rw [Subgroup.mem_bot.1 hγ, map_one, AlgEquiv.one_apply]

variable {A : Subgroup T.G} {x : T.X}

theorem val_unique_1 {a : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x a c') : c = c' := by
  obtain ⟨j, f, -, g, -, -, -, hg, ha, hc⟩ := h
  obtain ⟨j', f', -, g', -, -, -, hg', ha', hc'⟩ := h'
  have e : f * g' = f' * g := IsFractionRing.injective T.R T.Ω (by rw [map_mul, map_mul, ← ha, ← ha']; ring)
  have e2 := congrArg (T.ev x) e
  rw [map_mul, map_mul, ← hc, ← hc'] at e2
  have : (c - c') * (T.ev x g * T.ev x g') = 0 := by linear_combination e2
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hg hg')

theorem val_add_2 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a + b) (c + c') := by
  obtain ⟨j, f, hf, g, hg, transformed_vector_eigenvalue, con_105, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', h_diff_50, h_le_2147, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * g' + f' * g, add_mem_invariant_ring (fixed_torsion_mul_mem hf hg') (fixed_torsion_mul_mem hf' hg), g * g', fixed_torsion_mul_mem hg hg',
    ideal_tuple_condition_add (homogeneous_mul transformed_vector_eigenvalue h_le_2147) (by rw [add_comm]; exact homogeneous_mul h_diff_50 con_105), homogeneous_mul con_105 h_le_2147,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_add, map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_add, map_mul]; rw [← hc, ← hc']; ring

theorem val_mul_4 {a b : T.F} {c c' : ℂ} (h : Val A x a c) (h' : Val A x b c') : Val A x (a * b) (c * c') := by
  obtain ⟨j, f, hf, g, hg, transformed_vector_eigenvalue, con_105, hx, ha, hc⟩ := h
  obtain ⟨j', f', hf', g', hg', h_diff_50, h_le_2147, hx', ha', hc'⟩ := h'
  refine ⟨j + j', f * f', fixed_torsion_mul_mem hf hf', g * g', fixed_torsion_mul_mem hg hg', homogeneous_mul transformed_vector_eigenvalue h_diff_50, homogeneous_mul con_105 h_le_2147,
    by rw [map_mul]; exact mul_ne_zero hx hx', ?_, ?_⟩
  · simp only [map_mul]; rw [← ha, ← ha']; ring
  · simp only [map_mul]; rw [← hc, ← hc']; ring

theorem neg_preserves_val {a : T.F} {c : ℂ} (h : Val A x a c) : Val A x (-a) (-c) := by
  obtain ⟨j, f, hf, g, hg, transformed_vector_eigenvalue, con_105, hx, ha, hc⟩ := h
  refine ⟨j, -f, neg_mem_invariant_ring hf, g, hg, ideal_tuple_condition_neg transformed_vector_eigenvalue, con_105, hx, ?_, ?_⟩
  · simp only [map_neg]; rw [← ha]; ring
  · simp only [map_neg]; rw [← hc]; ring

theorem val_zero_5 : Val A x (0 : T.F) 0 :=
  ⟨0, 0, zero_mem_invariant_ring, 1, one_mem_fixed_subring, zero_satisfies_ideal_tuple 0, ideal_tuple_zero_one_1, by simp, by simp, by simp⟩

theorem val_one_2 : Val A x (1 : T.F) 1 :=
  ⟨0, 1, one_mem_fixed_subring, 1, one_mem_fixed_subring, ideal_tuple_zero_one_1, ideal_tuple_zero_one_1, by simp, by simp, by simp⟩

theorem val_inv_2 {a : T.F} {c : ℂ} (h : Val A x a c) (hc0 : c ≠ 0) : Val A x a⁻¹ c⁻¹ := by
  obtain ⟨j, f, hf, g, hg, transformed_vector_eigenvalue, con_105, hx, ha, hc⟩ := h
  have hfx : T.ev x f ≠ 0 := by rw [← hc]; exact mul_ne_zero hc0 hx
  have eq_zero_of_rat_mul_integral : T.ι f ≠ 0 := by
    intro h0; apply hfx
    rw [(IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm)), map_zero]
  have hφ : T.φ a ≠ 0 := by intro h0; apply eq_zero_of_rat_mul_integral; rw [← ha, h0, zero_mul]
  refine ⟨j, g, hg, f, hf, con_105, transformed_vector_eigenvalue, hfx, ?_, ?_⟩
  · rw [map_inv₀, ← ha]; field_simp
  · rw [← hc]; field_simp

end h_arg_13219

def level_value_subring (T : CompatibleLevelOperators) (A : Subgroup T.G) (x : T.X) : Subring T.F where
  carrier := {a | ∃ c, Val A x a c}
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, val_mul_4 h h'⟩
  one_mem' := ⟨1, val_one_2⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, val_add_2 h h'⟩
  zero_mem' := ⟨0, val_zero_5⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, neg_preserves_val h⟩

theorem mem_valuation_domain_iff {T : CompatibleLevelOperators} {A : Subgroup T.G} {x : T.X} {a : T.F} : a ∈ level_value_subring T A x ↔ ∃ c, Val A x a c := Iff.rfl

def valuation_eval_hom (T : CompatibleLevelOperators) (A : Subgroup T.G) (x : T.X) : level_value_subring T A x →+* ℂ where
  toFun a := Classical.choose a.2
  map_one' := val_unique_1 (Classical.choose_spec (level_value_subring T A x).one_mem) val_one_2
  map_mul' a b := val_unique_1 (Classical.choose_spec (a * b).2) (val_mul_4 (Classical.choose_spec a.2) (Classical.choose_spec b.2))
  map_zero' := val_unique_1 (Classical.choose_spec (level_value_subring T A x).zero_mem) val_zero_5
  map_add' a b := val_unique_1 (Classical.choose_spec (a + b).2) (val_add_2 (Classical.choose_spec a.2) (Classical.choose_spec b.2))

theorem val_of_integral_element {T : CompatibleLevelOperators} {A : Subgroup T.G} {x : T.X} (a : level_value_subring T A x) : Val A x a.1 (valuation_eval_hom T A x a) :=
  Classical.choose_spec a.2

theorem exists_local_evaluation_hom (T : CompatibleLevelOperators) (A : Subgroup T.G) (x : T.X) : ∃ (L : Subring T.F) (ε : L →+* ℂ),
    (∀ a c, Val A x a c ↔ ∃ h : a ∈ L, ε ⟨a, h⟩ = c) ∧ ∀ a : L, ε a ≠ 0 → a.1⁻¹ ∈ L := by
  refine ⟨level_value_subring T A x, valuation_eval_hom T A x, fun a c => ⟨fun h => ⟨⟨c, h⟩, val_unique_1 (val_of_integral_element ⟨a, ⟨c, h⟩⟩) h⟩, ?_⟩, ?_⟩
  · rintro ⟨ha, rfl⟩; exact val_of_integral_element ⟨a, ha⟩
  · intro a ha; exact ⟨_, val_inv_2 (val_of_integral_element a) ha⟩

def lift_range_element {S : Type} [Ring S] (T : CompatibleLevelOperators) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) : T.F :=
  Classical.choose (RingHom.mem_range.1 (h s))

theorem map_lifted_preimage {S : Type} [Ring S] (T : CompatibleLevelOperators) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (lift_range_element T Ψ h s) = Ψ s := Classical.choose_spec (RingHom.mem_range.1 (h s))

def factor_ring_hom_through_range {S : Type} [Ring S] (T : CompatibleLevelOperators) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) : S →+* T.F where
  toFun := lift_range_element T Ψ h
  map_one' := T.φ.injective (by rw [map_lifted_preimage, map_one, map_one])
  map_mul' a b := T.φ.injective (by rw [map_lifted_preimage, map_mul, map_mul, map_lifted_preimage, map_lifted_preimage])
  map_zero' := T.φ.injective (by rw [map_lifted_preimage, map_zero, map_zero])
  map_add' a b := T.φ.injective (by rw [map_lifted_preimage, map_add, map_add, map_lifted_preimage, map_lifted_preimage])

theorem map_lift_range_element {S : Type} [Ring S] (T : CompatibleLevelOperators) (Ψ : S →+* T.Ω) (h : ∀ s, Ψ s ∈ T.φ.range) (s : S) :
    T.φ (factor_ring_hom_through_range T Ψ h s) = Ψ s := map_lifted_preimage T Ψ h s

section h_arg_11090
variable {T : CompatibleLevelOperators}

def level_transport_equiv (T : CompatibleLevelOperators) (g : T.G) : T.Ω ≃+* T.Ω := T.ext (T.ρ g).toRingEquiv

theorem lifted_action_embedding (g : T.G) (r : T.R) : level_transport_equiv T g (T.ι r) = T.ι (T.ρ g r) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ r

theorem rho_apply_inv (g : T.G) (r : T.R) : T.ρ g (T.ρ g⁻¹ r) = r := by
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

theorem action_inv_cancel_5 (g : T.G) (y : T.Ω) : level_transport_equiv T g (level_transport_equiv T g⁻¹ y) = y := by
  have : ((level_transport_equiv T g).toRingHom.comp (level_transport_equiv T g⁻¹).toRingHom) = RingHom.id T.Ω := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors T.R)
    ext r
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingHom.id_apply]
    rw [lifted_action_embedding, lifted_action_embedding, rho_apply_inv]
  exact congrArg (fun ψ => ψ y) this

theorem eval_action_3 (g : T.G) (f : T.R) (x : T.X) : T.ev x (T.ρ g f) = T.ev (g⁻¹ • x) f := by
  have := T.eval_smul_transform g f (g⁻¹ • x)
  rwa [smul_inv_smul] at this

theorem ideal_tuple_stable {j : ℕ} {f : T.R} (g : T.G) (hf : T.ideal_tuple_condition j f) : T.ideal_tuple_condition j (T.ρ g f) :=
  weight_iff_eval_smul.2 fun s x => by rw [eval_action_3, eval_action_3, T.adjoint_commutator_estimate, weight_iff_eval_smul.1 hf]

theorem translate_mem_map_range (g : T.G) (a : T.F) : level_transport_equiv T g (T.φ a) ∈ T.φ.range := by
  obtain ⟨j, f, h, hf, hh, ha⟩ := (T.mem_range_iff_exists_quotient (T.φ a)).1 (RingHom.mem_range_self _ _)
  refine (T.mem_range_iff_exists_quotient _).2 ⟨j, T.ρ g f, T.ρ g h, ideal_tuple_stable g hf, ideal_tuple_stable g hh, ?_⟩
  rw [ha, map_div₀, lifted_action_embedding, lifted_action_embedding]

def right_field_action (T : CompatibleLevelOperators) (g : T.G) : T.F →+* T.F :=
  factor_ring_hom_through_range T ((level_transport_equiv T g).toRingHom.comp T.φ) (fun a => translate_mem_map_range g a)

theorem embedding_action_commutes (g : T.G) (a : T.F) : T.φ (right_field_action T g a) = level_transport_equiv T g (T.φ a) :=
  map_lift_range_element T _ _ a

theorem exists_equivariant_realization (T : CompatibleLevelOperators) : ∀ g : T.G, ∃ π, Int_100 g π ∧ ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c := by
  intro g
  refine ⟨right_field_action T g⁻¹, fun a => embedding_action_commutes g⁻¹ a, fun x a c => ⟨?_, ?_⟩⟩
  · rintro ⟨j, f, -, h, -, transformed_vector_eigenvalue, h_diff_78, hx, ha, hc⟩
    refine ⟨j, T.ρ g f, mem_fixed_space_bot _, T.ρ g h, mem_fixed_space_bot _, ideal_tuple_stable g transformed_vector_eigenvalue, ideal_tuple_stable g h_diff_78,
      by rwa [T.eval_smul_transform], ?_, by rw [T.eval_smul_transform, T.eval_smul_transform]; exact hc⟩
    rw [embedding_action_commutes] at ha
    have := congrArg (level_transport_equiv T g) ha
    rwa [map_mul, action_inv_cancel_5, lifted_action_embedding, lifted_action_embedding] at this
  · rintro ⟨j, f, -, h, -, transformed_vector_eigenvalue, h_diff_78, hx, ha, hc⟩
    refine ⟨j, T.ρ g⁻¹ f, mem_fixed_space_bot _, T.ρ g⁻¹ h, mem_fixed_space_bot _, ideal_tuple_stable g⁻¹ transformed_vector_eigenvalue, ideal_tuple_stable g⁻¹ h_diff_78,
      by rwa [eval_action_3, inv_inv], ?_, by rw [eval_action_3, eval_action_3, inv_inv]; exact hc⟩
    rw [embedding_action_commutes, ← lifted_action_embedding, ← lifted_action_embedding, ← map_mul, ha]

theorem map_ne_zero_of_eval_ne_zero {f : T.R} {x : T.X} (h : T.ev x f ≠ 0) : T.ι f ≠ 0 := by
  intro h0; apply h
  rw [IsFractionRing.injective T.R T.Ω (h0.trans (map_zero _).symm), map_zero]

theorem coordinate_ratio_mem_range (m : T.PadicComplexRealization) (i0 l : m.κ) : T.ι (m.z l) / T.ι (m.z i0) ∈ T.φ.range :=
  (T.mem_range_iff_exists_quotient _).2 ⟨1, m.z l, m.z i0, m.map_zeta_ratio_inv_action l, m.map_zeta_ratio_inv_action i0, rfl⟩

def differential_span_entry (m : T.PadicComplexRealization) (i0 l : m.κ) : T.F := Classical.choose (RingHom.mem_range.1 (coordinate_ratio_mem_range m i0 l))

theorem map_differential_span_entry (m : T.PadicComplexRealization) (i0 l : m.κ) : T.φ (differential_span_entry m i0 l) = T.ι (m.z l) / T.ι (m.z i0) :=
  Classical.choose_spec (RingHom.mem_range.1 (coordinate_ratio_mem_range m i0 l))

theorem sum_derivation_apply_2 {ι : Type} (s : Finset ι) (D : ι → Derivation ℤ T.F T.F) (a : T.F) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

theorem derivation_basis_expansion (D : Derivation ℤ T.F T.F) (y : T.F) : D y = ∑ a, T.d.repr D a * T.d a y := by
  conv_lhs => rw [← T.d.sum_repr D]
  rw [sum_derivation_apply_2]
  simp only [Derivation.smul_apply, smul_eq_mul]

theorem derivation_eq_sum_partial {n : ℕ} (hn : n = T.n) (t : Fin n → T.F) (d : Fin n → Derivation ℤ T.F T.F)
    (ht : ∀ i b, d i (t b) = if i = b then 1 else 0) (D : Derivation ℤ T.F T.F) (a : T.F) :
    D a = ∑ j, D (t j) * d j a := by
  subst hn
  have hNM : (Matrix.of fun i a => T.d.repr (d i) a) * (Matrix.of fun a b => T.d a (t b)) = 1 := by
    ext i b
    rw [Matrix.mul_apply, Matrix.one_apply, ← ht i b, derivation_basis_expansion (d i) (t b)]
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
        rw [derivation_basis_expansion D (t j), derivation_basis_expansion (d j) a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a'', (∑ j, (∑ a', T.d.repr D a' * T.d a' (t j)) * T.d.repr (d j) a'') * T.d a'' a := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = ∑ a'', T.d.repr D a'' * T.d a'' a := Finset.sum_congr rfl fun a'' _ => by rw [key]
    _ = D a := (derivation_basis_expansion D a).symm

theorem exists_generated_function_chart (m : T.PadicComplexRealization) (x : T.X) : ∃ c : ConvexCoordinateChart m T.n, c.GeneratedFunctionAlgebra x := by
  obtain ⟨I, hI, -⟩ := m.scalar_eq_zero_of_tangent_relation x
  let t : Fin T.n → T.F := fun b => differential_span_entry m (I 0) (I b.succ)
  have hM : (Matrix.of fun a b => T.d a (t b)).det ≠ 0 := by
    intro h0
    have hj := m.jac I t (fun b => map_differential_span_entry m (I 0) (I b.succ))
    rw [CompatibleLevelOperators.compact_chart_density_gluing, h0, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, mul_zero] at hj
    apply hI
    rw [map_mul, IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm), map_zero, mul_zero]
  let d : Fin T.n → Derivation ℤ T.F T.F := fun i => ∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a
  refine ⟨⟨I, rfl, t, d, fun b => ⟨map_differential_span_entry m (I 0) (I b.succ), fun i => ?_⟩⟩, hI⟩
  show (∑ a, (Matrix.of fun a b => T.d a (t b))⁻¹ i a • T.d a) (t b) = _
  rw [sum_derivation_apply_2]
  simp only [Derivation.smul_apply, smul_eq_mul]
  have := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM)) i) b
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simpa only [Matrix.of_apply] using this

theorem derivation_algebraic_number_eq_zero {K : Type} [Field K] (ψ : Alg_100 →+* K) (D : Derivation ℤ K K) (q : Alg_100) : D (ψ q) = 0 := by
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

theorem subgroup_fixes_coordinates_1 (m : T.PadicComplexRealization) {γ : T.G} (hγ : γ ∈ m.Γ) (l : m.κ) : T.ρ γ (m.z l) = m.z l :=
  (m.full _).2 (Algebra.subset_adjoin ⟨l, rfl⟩) γ hγ

theorem differential_span_entry_invariant (m : T.PadicComplexRealization) {γ : T.G} (hγ : γ ∈ m.Γ) (i0 l : m.κ) : right_field_action T γ (differential_span_entry m i0 l) = differential_span_entry m i0 l :=
  T.φ.injective (by rw [embedding_action_commutes, map_differential_span_entry, map_div₀, lifted_action_embedding, lifted_action_embedding, subgroup_fixes_coordinates_1 m hγ, subgroup_fixes_coordinates_1 m hγ])

theorem field_action_inv_cancel (γ : T.G) (a : T.F) : right_field_action T γ (right_field_action T γ⁻¹ a) = a :=
  T.φ.injective (by rw [embedding_action_commutes, embedding_action_commutes, action_inv_cancel_5])

theorem derivation_transform_of_coordinate_ratios (m : T.PadicComplexRealization) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) {γ : T.G} (hγ : γ ∈ m.Γ) (i : Fin T.n) (a : T.F)
    (ha : right_field_action T γ⁻¹ a = a) : right_field_action T γ (d i a) = d i a := by
  have h_loc_23031 : ∀ b, right_field_action T γ⁻¹ (t b) = t b := fun b => T.φ.injective (by
    rw [embedding_action_commutes, ht, map_div₀, lifted_action_embedding, lifted_action_embedding, subgroup_fixes_coordinates_1 m (inv_mem hγ), subgroup_fixes_coordinates_1 m (inv_mem hγ)])
  let D' : Derivation ℤ T.F T.F := Derivation.mk'
    { toFun := fun a => right_field_action T γ (d i (right_field_action T γ⁻¹ a)),
      map_add' := fun a b => by simp only [map_add],
      map_smul' := fun r a => by simp only [map_zsmul, RingHom.id_apply] }
    (fun a b => by
      show right_field_action T γ (d i (right_field_action T γ⁻¹ (a * b))) = a • right_field_action T γ (d i (right_field_action T γ⁻¹ b)) + b • right_field_action T γ (d i (right_field_action T γ⁻¹ a))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, field_action_inv_cancel, field_action_inv_cancel,
        smul_eq_mul, smul_eq_mul])
  have h_loc_23477 : ∀ b, D' (t b) = if i = b then 1 else 0 := by
    intro b
    show right_field_action T γ (d i (right_field_action T γ⁻¹ (t b))) = _
    rw [h_loc_23031, hdt]
    split_ifs <;> simp
  have h := derivation_eq_sum_partial rfl t d hdt D' a
  simp only [h_loc_23477, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  have h2 : D' a = right_field_action T γ (d i a) := by show right_field_action T γ (d i (right_field_action T γ⁻¹ a)) = _; rw [ha]
  rw [← h2, h]

theorem coordinate_derivation_at_point (m : T.PadicComplexRealization) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F) (d : Fin T.n → Derivation ℤ T.F T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)))
    (hdt : ∀ i b, d i (t b) = if i = b then 1 else 0) (x : T.X) (hx : T.ev x (m.z (I 0) * m.J I) ≠ 0)
    (i : Fin T.n) (l : m.κ) : ∃ r, r ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ ∧ T.ideal_tuple_condition (T.k * (T.n + 1) + 1) r ∧
      T.φ (d i (differential_span_entry m (I 0) l)) * T.ι (m.J I) = T.ι r := by
  set u := differential_span_entry m (I 0) l with hu
  have blo_104 : T.ev x (m.J I) ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hx)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ a', T.d a' u = ∑ j, T.d a' (t j) * d j u := fun a' => derivation_eq_sum_partial rfl t d hdt (T.d a') u
  have hI0 : (Function.update I i.succ l) 0 = I 0 := Function.update_of_ne (Fin.succ_ne_zero i).symm l I
  have h_loc_18595 : ∀ b, T.φ ((Function.update t i u) b) = T.ι (m.z ((Function.update I i.succ l) b.succ)) / T.ι (m.z ((Function.update I i.succ l) 0)) := by
    intro b; rw [hI0]
    by_cases hb : b = i
    · subst hb; rw [Function.update_self, Function.update_self]; exact map_differential_span_entry m (I 0) l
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
    rw [← lifted_action_embedding, hr0, map_mul, lifted_action_embedding, m.lift_period_matrix I γ hγ, ← embedding_action_commutes,
      derivation_transform_of_coordinate_ratios m I t d ht hdt hγ i u (differential_span_entry_invariant m (inv_mem hγ) (I 0) l)]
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
    apply ideal_tuple_cancel_right hg10 hg1
    rw [h_le_5412, show T.k * (T.n + 1) + 1 + derivation_coordinate_eq_sum = 1 * (T.k * (T.n + 1)) + (1 + derivation_coordinate_eq_sum) by ring]
    exact homogeneous_mul (ideal_tuple_condition_pow_1 (m.map_zeta_ratio_inv_action (I 0)) _) (homogeneous_mul T.denominator_ne_zero_and_spec.2 hf1)
  have h_loc_14174 : T.ideal_tuple_condition (T.k * (T.n + 1) + 1) tendsto_inv_pow_at_top_zero := by
    obtain ⟨deriv_eq_sub_base_value, f2, g2, hf2, hg2, intertwine_transformed_operator⟩ := (T.mem_range_iff_exists_quotient _).1 (RingHom.mem_range_self T.φ (d i u))
    by_cases h_le_3357 : g2 = 0
    · have h0 : tendsto_inv_pow_at_top_zero = 0 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [hr0, intertwine_transformed_operator, h_le_3357, map_zero, div_zero, mul_zero]
      rw [h0]; exact zero_satisfies_ideal_tuple _
    · apply ideal_tuple_cancel_right h_le_3357 hg2
      have h1 : tendsto_inv_pow_at_top_zero * g2 = m.J I * f2 := by
        apply IsFractionRing.injective T.R T.Ω
        rw [map_mul, map_mul, hr0, intertwine_transformed_operator, mul_assoc,
          div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 h_le_3357)]
      rw [h1]; exact homogeneous_mul h_loc_17492 hf2
  exact ⟨tendsto_inv_pow_at_top_zero, h_mem_1789, h_loc_14174, by rw [hr0, mul_comm]⟩

theorem eval_scaled_of_homogeneous {σ R S : Type} [Fintype σ] [CommSemiring R] [CommSemiring S] (f : R →+* S) (v : σ → S) (c : S)
    {Q : MvPolynomial σ R} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    MvPolynomial.eval₂ f (fun l => c * v l) Q = c ^ i * MvPolynomial.eval₂ f v Q := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ l, e l = i := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hQ (MvPolynomial.mem_support_iff.1 he)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

theorem ev_aeval_coordinates (m : T.PadicComplexRealization) (x : T.X) (Q : MvPolynomial m.κ Alg_100) :
    T.ev x (MvPolynomial.aeval m.z Q) = MvPolynomial.aeval (fun l => T.ev x (m.z l)) Q := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem ideal_tuple_of_homogeneous_aeval_1 (m : T.PadicComplexRealization) {Q : MvPolynomial m.κ Alg_100} {i : ℕ} (hQ : Q.IsHomogeneous i) :
    T.ideal_tuple_condition i (MvPolynomial.aeval m.z Q) := weight_iff_eval_smul.2 fun s x => by
  rw [ev_aeval_coordinates, ev_aeval_coordinates]
  have h : (fun l => T.ev (s • x) (m.z l)) = fun l => s.1 * T.ev x (m.z l) :=
    funext fun l => by rw [weight_iff_eval_smul.1 (m.map_zeta_ratio_inv_action l) s x, pow_one]
  rw [h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval_scaled_of_homogeneous _ _ _ hQ]

def algebraic_numbers_hom (T : CompatibleLevelOperators) : Alg_100 →+* T.F :=
  factor_ring_hom_through_range T (T.ι.comp (algebraMap Alg_100 T.R)) (fun q => (T.mem_range_iff_exists_quotient _).2 ⟨0, algebraMap Alg_100 T.R q, 1, algebra_map_mem_level_zero_1 q, ideal_tuple_zero_one_1,
    by rw [RingHom.comp_apply, map_one, div_one]⟩)

theorem map_algebraic_numbers_hom (q : Alg_100) : T.φ (algebraic_numbers_hom T q) = T.ι (algebraMap Alg_100 T.R q) := map_lift_range_element T _ _ q


end h_arg_11090

section h_arg_7827
variable {T : CompatibleLevelOperators}

def polynomial_coefficients {σ : Type} (P : MvPolynomial σ Alg_100) : Finset Alg_100 := P.support.image fun s => P.coeff s

theorem coeff_mem_of_mem_support {σ : Type} (P : MvPolynomial σ Alg_100) {s : σ →₀ ℕ} (hs : s ∈ P.support) : P.coeff s ∈ polynomial_coefficients P :=
  Finset.mem_image_of_mem _ hs

theorem ideal_tuple_finset_prod {ι : Type} (s : Finset ι) (j : ι → ℕ) (g : ι → T.R) (h : ∀ i ∈ s, T.ideal_tuple_condition (j i) (g i)) :
    T.ideal_tuple_condition (∑ i ∈ s, j i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (ideal_tuple_zero_one_1 (T := T))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact homogeneous_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem exists_homogeneous_polynomial_representation (m : T.PadicComplexRealization) {j : ℕ} {f : T.R} (hf : f ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ) (transformed_vector_eigenvalue : T.ideal_tuple_condition j f) :
    ∃ P : MvPolynomial m.κ Alg_100, P.IsHomogeneous j ∧ MvPolynomial.aeval m.z P = f := by
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial m.κ Alg_100, MvPolynomial.aeval m.z P = f := by
    have h1 : f ∈ (MvPolynomial.aeval (R := Alg_100) m.z).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (m.full f).1 hf
    exact (AlgHom.mem_range _).1 h1
  have hsum : f = ∑ i ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.aeval m.z (MvPolynomial.homogeneousComponent i P) := by
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
  obtain ⟨h1, h2⟩ := summands_eq_single transformed_vector_eigenvalue (fun i => ideal_tuple_of_homogeneous_aeval_1 m (MvPolynomial.homogeneousComponent_isHomogeneous i P)) hsum
  refine ⟨MvPolynomial.homogeneousComponent j P, MvPolynomial.homogeneousComponent_isHomogeneous j P, ?_⟩
  by_cases hj : j ∈ Finset.range (P.totalDegree + 1)
  · have := h1 j hj
    rw [if_pos rfl] at this
    exact this
  · rw [h2 hj, MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    simpa [Finset.mem_range, not_lt] using hj

def coordinate_eval_hom (m : T.PadicComplexRealization) (i0 : m.κ) : MvPolynomial m.κ Alg_100 →+* T.F :=
  MvPolynomial.eval₂Hom (algebraic_numbers_hom T) (fun l => differential_span_entry m i0 l)

theorem map_dehomogenized_polynomial (m : T.PadicComplexRealization) (i0 : m.κ) (h0 : T.ι (m.z i0) ≠ 0) {j : ℕ} {P : MvPolynomial m.κ Alg_100}
    (hP : P.IsHomogeneous j) : T.φ (coordinate_eval_hom m i0 P) = T.ι (MvPolynomial.aeval m.z P) / T.ι (m.z i0) ^ j := by
  have hc : T.φ.comp (algebraic_numbers_hom T) = T.ι.comp (algebraMap Alg_100 T.R) := RingHom.ext fun q => map_algebraic_numbers_hom q
  have hu' : (T.φ ∘ fun l => differential_span_entry m i0 l) = fun l => (T.ι (m.z i0))⁻¹ * (T.ι ∘ m.z) l :=
    funext fun l => by simp only [Function.comp, map_differential_span_entry, div_eq_inv_mul]
  rw [coordinate_eval_hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, hc, hu', eval_scaled_of_homogeneous _ _ _ hP,
    MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left T.ι, inv_pow, inv_mul_eq_div]

theorem eval_mem_closure_of_coeff_mem (m : T.PadicComplexRealization) (i0 : m.κ) (cs : Finset Alg_100) (B : Subring T.F) (hc : ∀ q ∈ cs, algebraic_numbers_hom T q ∈ B)
    (hu : ∀ l, differential_span_entry m i0 l ∈ B) (P : MvPolynomial m.κ Alg_100) (hP : ∀ s ∈ P.support, P.coeff s ∈ cs) :
    coordinate_eval_hom m i0 P ∈ B := by
  rw [coordinate_eval_hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  exact sum_mem fun s hs => mul_mem (hc _ (hP s hs)) (prod_mem fun l _ => pow_mem (hu l) _)

theorem eval_mem_generated_subring (m : T.PadicComplexRealization) (cs : Finset Alg_100) (P : MvPolynomial m.κ Alg_100) (hP : ∀ s ∈ P.support, P.coeff s ∈ cs) :
    MvPolynomial.aeval m.z P ∈ Subring.closure (algebraMap Alg_100 T.R '' cs ∪ Set.range m.z) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  exact sum_mem fun s hs => mul_mem (Subring.subset_closure
      (show algebraMap Alg_100 T.R (P.coeff s) ∈ algebraMap Alg_100 T.R '' (cs : Set Alg_100) ∪ Set.range m.z from Or.inl ⟨_, hP s hs, rfl⟩))
    (prod_mem fun l _ => pow_mem (Subring.subset_closure
      (show m.z l ∈ algebraMap Alg_100 T.R '' (cs : Set Alg_100) ∪ Set.range m.z from Or.inr ⟨l, rfl⟩)) _)

theorem jacobian_ideal_order (m : T.PadicComplexRealization) (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F)
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0))) (h_loc_16021 : m.J I ≠ 0) :
    T.ideal_tuple_condition (T.k * (T.n + 1) + 1) (m.J I) := by
  have h_ne_zero_1164 : T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k) ≠ 0 := by
    intro h0; apply h_loc_16021
    have hj := m.jac I t ht
    rw [CompatibleLevelOperators.compact_chart_density_gluing, h0, mul_zero, mul_zero] at hj
    exact IsFractionRing.injective T.R T.Ω (hj.trans (map_zero _).symm)
  obtain ⟨derivation_coordinate_eq_sum, f1, g1, hf1, hg1, he1⟩ :=
    (T.mem_range_iff_exists_quotient _).1 (RingHom.mem_range_self T.φ (↑T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k))
  have hg10 : g1 ≠ 0 := by rintro rfl; apply h_ne_zero_1164; rw [he1, map_zero, div_zero]
  have h_ne_zero_557 : T.ι g1 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 hg10
  have h_le_5412 : m.J I * g1 = m.z (I 0) ^ (T.k * (T.n + 1)) * (T.ν * f1) := by
    apply IsFractionRing.injective T.R T.Ω
    have hj := m.jac I t ht
    rw [CompatibleLevelOperators.compact_chart_density_gluing, he1] at hj
    rw [map_mul, hj, map_mul, map_pow, map_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ h_ne_zero_557]
  apply ideal_tuple_cancel_right hg10 hg1
  rw [h_le_5412, show T.k * (T.n + 1) + 1 + derivation_coordinate_eq_sum = 1 * (T.k * (T.n + 1)) + (1 + derivation_coordinate_eq_sum) by ring]
  exact homogeneous_mul (ideal_tuple_condition_pow_1 (m.map_zeta_ratio_inv_action (I 0)) _) (homogeneous_mul T.denominator_ne_zero_and_spec.2 hf1)

end h_arg_7827

theorem analytic_differential_bound_holds_2 : affine_relation_differential_bound := by
  intro T m n c x S hx hS
  classical
  obtain ⟨I, hn, t, d, ht⟩ := c
  subst hn
  have hx' : T.ev x (m.z (I 0) * m.J I) ≠ 0 := hx
  have mem_base_of_mem_dvr_localizations : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)) := fun b => (ht b).1
  have hdt : ∀ i b, d i (t b) = if i = b then 1 else 0 := fun i b => (ht b).2 i
  have h_loc_8439 : T.ev x (m.z (I 0)) ≠ 0 := left_ne_zero_of_mul (by rwa [map_mul] at hx')
  have hJx : T.ev x (m.J I) ≠ 0 := right_ne_zero_of_mul (by rwa [map_mul] at hx')
  have int_109 : T.ι (m.z (I 0)) ≠ 0 := map_ne_zero_of_eval_ne_zero h_loc_8439
  have h_ne_zero_647 : T.ι (m.J I) ≠ 0 := map_ne_zero_of_eval_ne_zero hJx
  have h_loc_17492 := jacobian_ideal_order m I t mem_base_of_mem_dvr_localizations (fun h => hJx (by rw [h, map_zero]))
  have hS' : ∀ f ∈ S, ∃ (j : ℕ) (F G : T.R), F ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ ∧ G ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ ∧ T.ideal_tuple_condition j F ∧ T.ideal_tuple_condition j G ∧
      T.ev x G ≠ 0 ∧ T.φ f * T.ι G = T.ι F := by
    intro f hf
    obtain ⟨z, j, F, hF, G, hG, h_loc_10630, h_le_3399, h_ne_zero_1114, he, -⟩ := hS f hf
    exact ⟨j, F, G, hF, hG, h_loc_10630, h_le_3399, h_ne_zero_1114, he⟩
  choose! automorphy_factor_pow_ne_zero_and_continuous LocalEvaluationField linear_independent_and_pow_smul_mem_span hFf hGf h_loc_10630 h_le_3399 h_ne_zero_1114 hfe using hS'
  have h_loc_8069 : ∀ f ∈ S, ∃ P : MvPolynomial m.κ Alg_100, P.IsHomogeneous (automorphy_factor_pow_ne_zero_and_continuous f) ∧ MvPolynomial.aeval m.z P = LocalEvaluationField f :=
    fun f hf => exists_homogeneous_polynomial_representation m (hFf f hf) (h_loc_10630 f hf)
  choose! indexed_substitution_condition h_arg_712 h_loc_22416 using h_loc_8069
  have h_le_837 : ∀ f ∈ S, ∃ P : MvPolynomial m.κ Alg_100, P.IsHomogeneous (automorphy_factor_pow_ne_zero_and_continuous f) ∧ MvPolynomial.aeval m.z P = linear_independent_and_pow_smul_mem_span f :=
    fun f hf => exists_homogeneous_polynomial_representation m (hGf f hf) (h_le_3399 f hf)
  choose! SignedConeAction h_arg_9726 hPG using h_le_837
  have hr' : ∀ rel_index_eq_map_mul_ker : Fin T.n × m.κ, ∃ r, r ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ ∧ T.ideal_tuple_condition (T.k * (T.n + 1) + 1) r ∧
      T.φ (d rel_index_eq_map_mul_ker.1 (differential_span_entry m (I 0) rel_index_eq_map_mul_ker.2)) * T.ι (m.J I) = T.ι r :=
    fun rel_index_eq_map_mul_ker => coordinate_derivation_at_point m I t d mem_base_of_mem_dvr_localizations hdt x hx' rel_index_eq_map_mul_ker.1 rel_index_eq_map_mul_ker.2
  choose rr h_arg_14704 h_arg_11891 h_arg_6215 using hr'
  have h_loc_4749 : ∀ rel_index_eq_map_mul_ker : Fin T.n × m.κ, ∃ P : MvPolynomial m.κ Alg_100, P.IsHomogeneous (T.k * (T.n + 1) + 1) ∧
      MvPolynomial.aeval m.z P = rr rel_index_eq_map_mul_ker := fun rel_index_eq_map_mul_ker => exists_homogeneous_polynomial_representation m (h_arg_14704 rel_index_eq_map_mul_ker) (h_arg_11891 rel_index_eq_map_mul_ker)
  choose IntegralFieldRealization h_arg_4555 h_le_7967 using h_loc_4749
  obtain ⟨is_admissible_sequence, h_arg_3081, hPJ⟩ := exists_homogeneous_polynomial_representation m (m.lift_period_matrix I) h_loc_17492
  obtain ⟨⟨c', h_arg_4491, h_lt_74⟩, -⟩ := (m.homogeneous_system_of_integral_extension (fun i => T.ev x (m.z i))).1 ⟨x, rfl⟩
  have h_monic_17 : MvPolynomial.aeval m.z (MvPolynomial.monomial c' (1 : Alg_100)) = m.compare_compatible_matrix_images c' := by
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]; rfl
  have h_loc_3302 : (MvPolynomial.monomial c' (1 : Alg_100)).IsHomogeneous m.e :=
    MvPolynomial.isHomogeneous_monomial _ (m.common_positive_degree.2 c' h_arg_4491)
  have h_loc_10002 : (MvPolynomial.X (I 0) : MvPolynomial m.κ Alg_100).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X _ _
  have hX : MvPolynomial.aeval m.z (MvPolynomial.X (I 0) : MvPolynomial m.κ Alg_100) = m.z (I 0) :=
    MvPolynomial.aeval_X _ _
  have h_ne_zero_1005 : T.ev x (m.compare_compatible_matrix_images c') ≠ 0 := by
    unfold CompatibleLevelOperators.PadicComplexRealization.compare_compatible_matrix_images
    rw [Finsupp.prod, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i hi => by rw [map_pow]; exact pow_ne_zero _ (h_lt_74 i hi)
  have h_ne_zero_1207 : T.ι (m.compare_compatible_matrix_images c') ≠ 0 := map_ne_zero_of_eval_ne_zero h_ne_zero_1005
  have h_loc_6204 : ∀ f ∈ S, T.ι (linear_independent_and_pow_smul_mem_span f) ≠ 0 := fun f hf => map_ne_zero_of_eval_ne_zero (h_ne_zero_1114 f hf)
  let Ps : Finset (MvPolynomial m.κ Alg_100) := ((S.image indexed_substitution_condition ∪ S.image SignedConeAction) ∪ Finset.univ.image IntegralFieldRealization) ∪
    {is_admissible_sequence, MvPolynomial.monomial c' 1, MvPolynomial.X (I 0)}
  let cs : Finset Alg_100 := Ps.biUnion polynomial_coefficients
  have hcs : ∀ P ∈ Ps, ∀ s ∈ P.support, P.coeff s ∈ cs := fun P hP s hs =>
    Finset.mem_biUnion.2 ⟨P, hP, coeff_mem_of_mem_support P hs⟩
  have h_mem_2419 : ∀ f ∈ S, indexed_substitution_condition f ∈ Ps := fun f hf =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem indexed_substitution_condition hf)))
  have h_mem_482 : ∀ f ∈ S, SignedConeAction f ∈ Ps := fun f hf =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem SignedConeAction hf)))
  have h_mem_150 : ∀ rel_index_eq_map_mul_ker, IntegralFieldRealization rel_index_eq_map_mul_ker ∈ Ps := fun rel_index_eq_map_mul_ker =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem IntegralFieldRealization (Finset.mem_univ rel_index_eq_map_mul_ker)))
  have h_mem_2228 : is_admissible_sequence ∈ Ps := Finset.mem_union_right _ (by simp)
  have h_loc_22860 : MvPolynomial.monomial c' (1 : Alg_100) ∈ Ps := Finset.mem_union_right _ (by simp)
  have h_loc_4568 : (MvPolynomial.X (I 0) : MvPolynomial m.κ Alg_100) ∈ Ps := Finset.mem_union_right _ (by simp)
  let u' : T.R := ∏ f ∈ S, linear_independent_and_pow_smul_mem_span f
  let u : T.R := m.z (I 0) * m.J I * m.compare_compatible_matrix_images c' * u'
  let e : ℕ := 1 + (T.k * (T.n + 1) + 1) + m.e + ∑ f ∈ S, automorphy_factor_pow_ne_zero_and_continuous f
  have h_loc_6971 : T.ideal_tuple_condition m.e (m.compare_compatible_matrix_images c') := by rw [← h_monic_17]; exact ideal_tuple_of_homogeneous_aeval_1 m h_loc_3302
  have hdu : T.ideal_tuple_condition e u :=
    homogeneous_mul (homogeneous_mul (homogeneous_mul (m.map_zeta_ratio_inv_action _) h_loc_17492) h_loc_6971) (ideal_tuple_finset_prod S automorphy_factor_pow_ne_zero_and_continuous linear_independent_and_pow_smul_mem_span h_le_3399)
  have h_loc_24253 : T.ev x u ≠ 0 := by
    simp only [u, u', map_mul, map_prod]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h_loc_8439 hJx) h_ne_zero_1005) (Finset.prod_ne_zero_iff.2 fun f hf => h_ne_zero_1114 f hf)
  have h_loc_9714 : T.ι u ≠ 0 := map_ne_zero_of_eval_ne_zero h_loc_24253
  have h_loc_24123 : T.ι u = T.ι (m.z (I 0)) * T.ι (m.J I) * T.ι (m.compare_compatible_matrix_images c') * ∏ f ∈ S, T.ι (linear_independent_and_pow_smul_mem_span f) := by
    simp only [u, u', map_mul, map_prod]
  let exists_finite_bihomogeneous_relations : Set T.Ω := insert (T.ι (m.z (I 0)) ^ e / T.ι u)
    ((fun q => T.ι (algebraMap Alg_100 T.R q)) '' (cs : Set Alg_100) ∪ Set.range fun i => T.ι (m.z i) / T.ι (m.z (I 0)))
  let C : Subring T.Ω := Subring.closure exists_finite_bihomogeneous_relations
  let A : Subring T.F := C.comap T.φ
  have hgr : exists_finite_bihomogeneous_relations ⊆ T.φ.range := by
    intro y hy
    rcases hy with rfl | ⟨q, -, rfl⟩ | ⟨i, rfl⟩
    · exact (T.mem_range_iff_exists_quotient _).2 ⟨e, _, u, by have h := ideal_tuple_condition_pow_1 (m.map_zeta_ratio_inv_action (I 0)) e; rwa [one_mul] at h, hdu, by rw [map_pow]⟩
    · exact (T.mem_range_iff_exists_quotient _).2 ⟨0, algebraMap Alg_100 T.R q, 1, algebra_map_mem_level_zero_1 q, ideal_tuple_zero_one_1, by rw [map_one, div_one]⟩
    · exact coordinate_ratio_mem_range m (I 0) i
  have h_loc_1261 : C ≤ T.φ.range := (Subring.closure_le).2 hgr
  have hA : A.map T.φ = C := by rw [Subring.map_comap_eq, inf_eq_left.2 h_loc_1261]
  have h_measurable_7 : ∀ a, a ∈ A ↔ T.φ a ∈ C := fun a => Iff.rfl
  have h_loc_24499 : ∀ q ∈ cs, algebraic_numbers_hom T q ∈ A := fun q hq => by
    rw [h_measurable_7, map_algebraic_numbers_hom]; exact Subring.subset_closure (Or.inr (Or.inl ⟨q, hq, rfl⟩))
  have h_le_5357 : ∀ l, differential_span_entry m (I 0) l ∈ A := fun l => by
    rw [h_measurable_7, map_differential_span_entry]; exact Subring.subset_closure (Or.inr (Or.inr ⟨l, rfl⟩))
  have hfac : ∀ P ∈ Ps, ∀ {j : ℕ} {g : T.R}, P.IsHomogeneous j → MvPolynomial.aeval m.z P = g →
      T.ι g / T.ι (m.z (I 0)) ^ j ∈ C := by
    intro P hP j g hh hg
    rw [← hg, ← map_dehomogenized_polynomial m (I 0) int_109 hh]
    exact eval_mem_closure_of_coeff_mem m (I 0) cs A h_loc_24499 h_le_5357 P (hcs P hP)
  have h_subset_27 : T.ι (m.z (I 0)) ^ e / T.ι u ∈ C := Subring.subset_closure (Set.mem_insert _ _)
  have h_loc_4560 : T.ι (m.z (I 0)) / T.ι (m.z (I 0)) ^ 1 ∈ C := hfac _ h_loc_4568 h_loc_10002 hX
  have h_ne_zero_1153 : T.ι (m.J I) / T.ι (m.z (I 0)) ^ (T.k * (T.n + 1) + 1) ∈ C := hfac _ h_mem_2228 h_arg_3081 hPJ
  have hMf : T.ι (m.compare_compatible_matrix_images c') / T.ι (m.z (I 0)) ^ m.e ∈ C := hfac _ h_loc_22860 h_loc_3302 h_monic_17
  have h_mem_1081 : ∀ f ∈ S, T.ι (linear_independent_and_pow_smul_mem_span f) / T.ι (m.z (I 0)) ^ (automorphy_factor_pow_ne_zero_and_continuous f) ∈ C := fun f hf =>
    hfac _ (h_mem_482 f hf) (h_arg_9726 f hf) (hPG f hf)
  have h_mem_1491 : ∀ f ∈ S, T.ι (LocalEvaluationField f) / T.ι (m.z (I 0)) ^ (automorphy_factor_pow_ne_zero_and_continuous f) ∈ C := fun f hf =>
    hfac _ (h_mem_2419 f hf) (h_arg_712 f hf) (h_loc_22416 f hf)
  have h_loc_1135 : ∀ rel_index_eq_map_mul_ker, T.ι (rr rel_index_eq_map_mul_ker) / T.ι (m.z (I 0)) ^ (T.k * (T.n + 1) + 1) ∈ C := fun rel_index_eq_map_mul_ker =>
    hfac _ (h_mem_150 rel_index_eq_map_mul_ker) (h_arg_4555 rel_index_eq_map_mul_ker) (h_le_7967 rel_index_eq_map_mul_ker)

  have hSA : ∀ f ∈ S, f ∈ A := by
    intro f hf
    rw [h_measurable_7]
    have h_ne_zero_347 : T.φ f = T.ι (LocalEvaluationField f) / T.ι (linear_independent_and_pow_smul_mem_span f) := by rw [eq_div_iff (h_loc_6204 f hf), hfe f hf]
    have height_bound_prod : ∏ f' ∈ S.erase f, (T.ι (linear_independent_and_pow_smul_mem_span f') / T.ι (m.z (I 0)) ^ automorphy_factor_pow_ne_zero_and_continuous f') ∈ C :=
      prod_mem fun f' hf' => h_mem_1081 f' (Finset.mem_of_mem_erase hf')
    have hQ : ∏ f' ∈ S.erase f, T.ι (linear_independent_and_pow_smul_mem_span f') ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f' hf' => h_loc_6204 f' (Finset.mem_of_mem_erase hf')
    have key : T.φ f = (T.ι (LocalEvaluationField f) / T.ι (m.z (I 0)) ^ automorphy_factor_pow_ne_zero_and_continuous f) * (T.ι (m.z (I 0)) ^ e / T.ι u) *
        ((T.ι (m.z (I 0)) / T.ι (m.z (I 0)) ^ 1) * (T.ι (m.J I) / T.ι (m.z (I 0)) ^ (T.k * (T.n + 1) + 1)) *
          (T.ι (m.compare_compatible_matrix_images c') / T.ι (m.z (I 0)) ^ m.e) * ∏ f' ∈ S.erase f, (T.ι (linear_independent_and_pow_smul_mem_span f') / T.ι (m.z (I 0)) ^ automorphy_factor_pow_ne_zero_and_continuous f')) := by
      rw [h_ne_zero_347, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, h_loc_24123, ← Finset.mul_prod_erase S _ hf]
      have he_eq : e = 1 + (T.k * (T.n + 1) + 1) + m.e + (automorphy_factor_pow_ne_zero_and_continuous f + ∑ f' ∈ S.erase f, automorphy_factor_pow_ne_zero_and_continuous f') := by
        simp only [e]; rw [Finset.add_sum_erase S automorphy_factor_pow_ne_zero_and_continuous hf]
      rw [he_eq]
      field_simp
      ring
    rw [key]
    exact mul_mem (mul_mem (h_mem_1491 f hf) h_subset_27) (mul_mem (mul_mem (mul_mem h_loc_4560 h_ne_zero_1153) hMf) height_bound_prod)
  have h_loc_20468 : ∏ f ∈ S, (T.ι (linear_independent_and_pow_smul_mem_span f) / T.ι (m.z (I 0)) ^ automorphy_factor_pow_ne_zero_and_continuous f) ∈ C := prod_mem fun f hf => h_mem_1081 f hf
  have h_loc_8590 : ∏ f ∈ S, T.ι (linear_independent_and_pow_smul_mem_span f) ≠ 0 := Finset.prod_ne_zero_iff.2 fun f hf => h_loc_6204 f hf
  have h_mem_176 : ∀ i l, d i (differential_span_entry m (I 0) l) ∈ A := by
    intro i l
    rw [h_measurable_7]
    have h_diff_31 : T.φ (d i (differential_span_entry m (I 0) l)) = T.ι (rr (i, l)) / T.ι (m.J I) := by
      rw [eq_div_iff h_ne_zero_647]; exact h_arg_6215 (i, l)
    have key : T.φ (d i (differential_span_entry m (I 0) l)) =
        (T.ι (rr (i, l)) / T.ι (m.z (I 0)) ^ (T.k * (T.n + 1) + 1)) * (T.ι (m.z (I 0)) ^ e / T.ι u) *
        ((T.ι (m.z (I 0)) / T.ι (m.z (I 0)) ^ 1) * (T.ι (m.compare_compatible_matrix_images c') / T.ι (m.z (I 0)) ^ m.e) *
          ∏ f ∈ S, (T.ι (linear_independent_and_pow_smul_mem_span f) / T.ι (m.z (I 0)) ^ automorphy_factor_pow_ne_zero_and_continuous f)) := by
      rw [h_diff_31, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, h_loc_24123]
      simp only [e]
      field_simp
      ring
    rw [key]
    exact mul_mem (mul_mem (h_loc_1135 (i, l)) h_subset_27) (mul_mem (mul_mem h_loc_4560 hMf) h_loc_20468)
  obtain ⟨V, hV⟩ := RingHom.mem_range.1 (hgr (Set.mem_insert _ _))
  have h_le_2823 : V ∈ A := by rw [h_measurable_7, hV]; exact h_subset_27
  have h_loc_11015 : T.φ (coordinate_eval_hom m (I 0) (MvPolynomial.X (I 0)) * coordinate_eval_hom m (I 0) is_admissible_sequence * coordinate_eval_hom m (I 0) (MvPolynomial.monomial c' 1) *
      ∏ f ∈ S, coordinate_eval_hom m (I 0) (SignedConeAction f)) = T.ι u / T.ι (m.z (I 0)) ^ e := by
    have h_mem_1725 : ∏ f ∈ S, T.φ (coordinate_eval_hom m (I 0) (SignedConeAction f)) = ∏ f ∈ S, (T.ι (linear_independent_and_pow_smul_mem_span f) / T.ι (m.z (I 0)) ^ automorphy_factor_pow_ne_zero_and_continuous f) :=
      Finset.prod_congr rfl fun f hf => by rw [map_dehomogenized_polynomial m (I 0) int_109 (h_arg_9726 f hf), hPG f hf]
    rw [map_mul, map_mul, map_mul, map_prod, h_mem_1725, map_dehomogenized_polynomial m (I 0) int_109 h_loc_10002, map_dehomogenized_polynomial m (I 0) int_109 h_arg_3081,
      map_dehomogenized_polynomial m (I 0) int_109 h_loc_3302, hX, hPJ, h_monic_17, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, h_loc_24123]
    simp only [e]
    field_simp
    ring
  let B : Subring T.F :=
    { carrier := {a | a ∈ A ∧ ∀ i, d i a ∈ A}
      zero_mem' := ⟨A.zero_mem, fun i => by rw [map_zero]; exact A.zero_mem⟩
      one_mem' := ⟨A.one_mem, fun i => by rw [Derivation.map_one_eq_zero]; exact A.zero_mem⟩
      add_mem' := fun {a b} ha hb => by
        obtain ⟨harnack_imaginary_part, polynomial_differentiation⟩ := ha
        obtain ⟨hb1, hb2⟩ := hb
        exact ⟨A.add_mem harnack_imaginary_part hb1, fun i => by rw [map_add]; exact A.add_mem (polynomial_differentiation i) (hb2 i)⟩
      neg_mem' := fun {a} ha => by
        obtain ⟨harnack_imaginary_part, polynomial_differentiation⟩ := ha
        exact ⟨A.neg_mem harnack_imaginary_part, fun i => by rw [map_neg]; exact A.neg_mem (polynomial_differentiation i)⟩
      mul_mem' := fun {a b} ha hb => by
        obtain ⟨harnack_imaginary_part, polynomial_differentiation⟩ := ha
        obtain ⟨hb1, hb2⟩ := hb
        exact ⟨A.mul_mem harnack_imaginary_part hb1, fun i => by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          exact A.add_mem (A.mul_mem harnack_imaginary_part (hb2 i)) (A.mul_mem hb1 (polynomial_differentiation i))⟩ }
  have h_mem_624 : ∀ a, a ∈ B ↔ a ∈ A ∧ ∀ i, d i a ∈ A := fun a => Iff.rfl
  have h_loc_13642 : ∀ q ∈ cs, algebraic_numbers_hom T q ∈ B := fun q hq =>
    (h_mem_624 _).2 ⟨h_loc_24499 q hq, fun i => by rw [derivation_algebraic_number_eq_zero]; exact A.zero_mem⟩
  have huB : ∀ l, differential_span_entry m (I 0) l ∈ B := fun l => (h_mem_624 _).2 ⟨h_le_5357 l, fun i => h_mem_176 i l⟩
  have h_loc_6117 : ∀ P ∈ Ps, coordinate_eval_hom m (I 0) P ∈ B := fun P hP => eval_mem_closure_of_coeff_mem m (I 0) cs B h_loc_13642 huB P (hcs P hP)
  have h_loc_2730 : coordinate_eval_hom m (I 0) (MvPolynomial.X (I 0)) * coordinate_eval_hom m (I 0) is_admissible_sequence * coordinate_eval_hom m (I 0) (MvPolynomial.monomial c' 1) *
      ∏ f ∈ S, coordinate_eval_hom m (I 0) (SignedConeAction f) ∈ B :=
    mul_mem (mul_mem (mul_mem (h_loc_6117 _ h_loc_4568) (h_loc_6117 _ h_mem_2228)) (h_loc_6117 _ h_loc_22860)) (prod_mem fun f hf => h_loc_6117 _ (h_mem_482 f hf))
  have hVU : V * (coordinate_eval_hom m (I 0) (MvPolynomial.X (I 0)) * coordinate_eval_hom m (I 0) is_admissible_sequence * coordinate_eval_hom m (I 0) (MvPolynomial.monomial c' 1) *
      ∏ f ∈ S, coordinate_eval_hom m (I 0) (SignedConeAction f)) = 1 := T.φ.injective (by
    rw [map_mul, hV, h_loc_11015, map_one]
    field_simp)
  have h_loc_5647 : V ∈ B := by
    refine (h_mem_624 _).2 ⟨h_le_2823, fun i => ?_⟩
    have h := congrArg (d i) hVU
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at h
    have h2 : d i V = -(V * V) * d i (coordinate_eval_hom m (I 0) (MvPolynomial.X (I 0)) * coordinate_eval_hom m (I 0) is_admissible_sequence *
        coordinate_eval_hom m (I 0) (MvPolynomial.monomial c' 1) * ∏ f ∈ S, coordinate_eval_hom m (I 0) (SignedConeAction f)) := by
      linear_combination V * h - (d i V) * hVU
    rw [h2]
    exact A.mul_mem (A.neg_mem (A.mul_mem h_le_2823 h_le_2823)) (((h_mem_624 _).1 h_loc_2730).2 i)
  have hgB : exists_finite_bihomogeneous_relations ⊆ (B.map T.φ : Set T.Ω) := by
    intro y hy
    rcases hy with rfl | ⟨q, hq, rfl⟩ | ⟨l, rfl⟩
    · exact Subring.mem_map.2 ⟨V, h_loc_5647, hV⟩
    · exact Subring.mem_map.2 ⟨algebraic_numbers_hom T q, h_loc_13642 q hq, map_algebraic_numbers_hom q⟩
    · exact Subring.mem_map.2 ⟨differential_span_entry m (I 0) l, huB l, map_differential_span_entry m (I 0) l⟩
  have hAB : ∀ a ∈ A, a ∈ B := by
    intro a ha
    have h1 : T.φ a ∈ B.map T.φ := (Subring.closure_le.2 hgB) ((h_measurable_7 a).1 ha)
    obtain ⟨b, hb, hba⟩ := Subring.mem_map.1 h1
    rwa [← T.φ.injective hba]
  refine ⟨⟨⟨I, rfl, t, d, ht⟩, e, u, cs, A, ⟨hdu, c', h_arg_4491, u', rfl, ?_⟩, hA,
    fun i a ha => ((h_mem_624 a).1 (hAB a ha)).2 i⟩, rfl, h_loc_24253, hSA⟩
  intro y hy
  rcases hy with rfl | rfl
  · show ∏ f ∈ S, linear_independent_and_pow_smul_mem_span f ∈ Subring.closure _
    exact prod_mem fun f hf => by rw [← hPG f hf]; exact eval_mem_generated_subring m cs (SignedConeAction f) (hcs _ (h_mem_482 f hf))
  · rw [← hPJ]; exact eval_mem_generated_subring m cs is_admissible_sequence (hcs _ h_mem_2228)

end finite_scale_index.valuation_matrix_subring
