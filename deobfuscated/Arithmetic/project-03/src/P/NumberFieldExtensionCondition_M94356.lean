module
public import P.GrowthEnvelope_M27489

@[expose] public section

namespace w_arith.V.Bounded_1.ExplicitInequalities_1

open AbcStatement_1 NumberField Height Module w_arith.V.EffectiveForm_1

def number_field_extension_condition_8 : Prop :=
  iterate_and_jump_growth_laws → ∀ G : ℕ → ℕ, Num_100 G → Num_100 (growth_envelope G) ∧ ∀ b, G b ≤ growth_envelope G b

def number_field_degree_condition_5 : Prop :=
  ∀ G H : ℕ → ℕ, (∀ b, G b ≤ H b) → bombieri_lang_height_bound_4 G (faltings_coset_bound G) → bombieri_lang_height_bound_4 H (faltings_coset_bound H)

def number_field_extension_condition_47 : Prop := Lang_1.number_field_extension_condition_47

def number_field_extension_condition_10 : Prop := Lang_1.number_field_extension_condition_10

def number_field_extension_condition_29 : Prop := Lang_1.number_field_extension_condition_29

end w_arith.V.Bounded_1.ExplicitInequalities_1
