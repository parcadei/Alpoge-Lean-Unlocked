import P.MollifySupportAndFderiv_M13943
set_option autoImplicit false

namespace Ana_100.PolynomialIdeal_5
open Submodule Ana_100.A

theorem det_valuation_bound_of_submatrix : intermediate_field_continuity_condition_4 := by
  intro ι p hp B L M
  have f1 : (1 : RootCorootAxioms p).FG := one_eq_span (R := ℂ) (A := PadicComplexValuation ι ⧸ p) ▸ fg_span_singleton _
  have n1 : (1 : RootCorootAxioms p) ≠ ⊥ := one_ne_zero
  have le : B ≤ L → A.Sub B L := fun h => ⟨1, 1, one_ne_zero, n1, f1, by rwa [← one_eq_span, one_mul, mul_one, mul_one]⟩
  have it : ∀ {G N : RootCorootAxioms p}, G * B * N ≤ L * N → ∀ j, G ^ j * B ^ j * N ≤ L ^ j * N := fun {G N} h j => by
    induction j with
    | zero => simp
    | succ j ih => calc
      _ = G * B * (G ^ j * B ^ j * N) := by ring
      _ ≤ L ^ j * (G * B * N) := (mul_le_mul_right ih _).trans_eq (by ring)
      _ ≤ _ := (mul_le_mul_right h _).trans_eq (by ring)
  refine ⟨le, fun ⟨g, N, symmetric_shear_conjugation, is_compatible_lie_extension, f, h⟩ ⟨g', N', h_loc_15360, h_loc_457, f', h'⟩ => ⟨g * g', N * N', mul_ne_zero symmetric_shear_conjugation h_loc_15360, mul_ne_zero is_compatible_lie_extension h_loc_457, f.mul f', ?_⟩,
    fun ⟨g, N, symmetric_shear_conjugation, is_compatible_lie_extension, f, h⟩ => ⟨g, N, symmetric_shear_conjugation, is_compatible_lie_extension, f, (le_of_eq_of_le (by ring) (mul_le_mul_left h M)).trans_eq (by ring)⟩,
    fun ⟨g, N, symmetric_shear_conjugation, is_compatible_lie_extension, f, h⟩ n => ⟨g ^ n, N, pow_ne_zero n symmetric_shear_conjugation, is_compatible_lie_extension, f, by rw [← Set.singleton_pow, ← span_pow]; exact it h n⟩, fun h _ => ?_,
    fun n f h => ?_, fun ⟨g, N, symmetric_shear_conjugation, is_compatible_lie_extension, f, h⟩ => ⟨N, is_compatible_lie_extension, f, fun j E even_coordinate_form fL => ?_⟩, fun κ κ' _ _ s s' => ⟨fg_span (Set.finite_range _),
      span_eq_bot.trans (Set.forall_mem_range.trans (forall_congr' fun _ => Ideal.Quotient.eq_zero_iff_mem)),
      (congrArg _ (Set.ext fun x => ?_)).trans (span_mul_span ℂ _ _).symm, fun I _ μ t => (congrArg _ (Set.ext fun x => ?_)).trans (prod_span _ _).symm⟩⟩
  · rw [← Set.singleton_mul_singleton, ← span_mul_span]
    calc
      _ = span ℂ {g} * B * N * (span ℂ {g'} * N') := by ring
      _ ≤ span ℂ {g'} * L * N' * N := (mul_le_mul_left h _).trans_eq (by ring)
      _ ≤ _ := (mul_le_mul_left h' _).trans_eq (by ring)
  · obtain ⟨g, m, symmetric_shear_conjugation⟩ := exists_mem_ne_zero_of_ne_bot h
    exact ⟨g, 1, symmetric_shear_conjugation, n1, f1, mul_le_mul_left ((mul_comm _ _).trans_le (mul_le_mul_right ((span_singleton_le_iff_mem _ _).2 m) _)) _⟩
  · by_cases z : B = ⊥
    · exact le (z.trans_le bot_le)
    · exact ⟨1, B ^ n, one_ne_zero, pow_ne_zero n z, f.pow n, by rwa [← one_eq_span, one_mul, ← pow_succ']⟩
  · obtain ⟨x, m, x0⟩ := exists_mem_ne_zero_of_ne_bot is_compatible_lie_extension
    have := Module.Finite.iff_fg.2 (((fL.pow j).mul even_coordinate_form).mul f)
    have w : span ℂ {g} ^ j * N * (B ^ j * E) ≤ L ^ j * E * N := (le_of_eq_of_le (by ring) (mul_le_mul_left (it h j) E)).trans_eq (by ring)
    exact LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.mulLeft ℂ (g ^ j * x)).restrict fun y my =>
      w (mul_mem_mul (mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self g) j) m) my))
      fun y y' e => Subtype.ext (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j symmetric_shear_conjugation) x0) (congrArg Subtype.val e))
  · exact ⟨fun ⟨k, e⟩ => ⟨_, ⟨k.1, rfl⟩, _, ⟨k.2, rfl⟩, e⟩, fun ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, e⟩ => ⟨(a, b), e⟩⟩
  · refine ⟨fun ⟨k, e⟩ => (Set.mem_fintype_prod _ _).2 ⟨_, fun i => ⟨k i, rfl⟩, (map_prod _ _ _).symm.trans e⟩, fun h => ?_⟩
    obtain ⟨g, a, rfl⟩ := (Set.mem_fintype_prod _ _).1 h
    choose k hk using a
    exact ⟨k, (map_prod _ _ _).trans (Finset.prod_congr rfl fun i _ => hk i)⟩
end Ana_100.PolynomialIdeal_5
