# Anti-unification in PVS

This repository includes the verification of syntactic, commutative, and associative, commutative and associative-commutative anti-unification functional algorithms in the Prototype Verification System.

The development contains the specifications of syntactic, commutative, and A+C+AC anti-unification algorithms and proofs of their soundness and completeness.  In addition, it includes a proof of functional equivalence of the commutative algorithm and the syntactic algorithm, for C-free problems, and of the AC algorithm and the C-algorithm for A-free problems, and of the AC algorithm and the syntactic algorithm for A-free and C-free problems (conservativeness). 

The hierarchy of the syntactic and commutative development is given in the file [hierarchy_PVS-antiunif.pdf](hierarchy_PVS-antiunif.pdf), and running examples can be visualized through the files [traces.pdf](traces.pdf) and [traces.html](traces.html).
The hierarchy of the whole development, including the AC case, is given in the file [report_AC/AC_antiunif_report.pdf](report_AC/AC_antiunif_report.pdf), and running examples can be visualized through the file [python_model/traces_AC.html](python_model/traces_AC.html).

## Extension to associative (A), commutative (C) and associative-commutative (AC) symbols

The branch `AC-antiunification-in-PVS` extends the development to signatures that combine free, A, C and AC function symbols. The theories are parameterized by the predicates `A_symbol` and `C_symbol` (AC symbols satisfy both, free symbols neither), and no ASSUMPTION is placed on them, so the extension is conservative.

* **Terms, equality and substitutions modulo AC:** `first_order_AC_terms`, `index_matching`, `first_order_AC_equality` (the decidable equality `eq_AC`), `first_order_AC_substitution` and `first_order_AC_conservativity`.
* **Algorithm:** `antiunifyAC`, in the theories `antiunif_AC`, `antiunif_AC_dec2`, `antiunif_AC_decl`, `antiunif_AC_dec_select`, `antiunif_AC_algorithm`, `AC_choices` and `AC_inversion`. The decomposition rules for A and AC symbols branch over all splittings (A) and all partitions (AC) of the flattened arguments. Termination is proved with a multiset measure.
* **Soundness:** `AC_antiunify_is_sound` (theory `antiunif_AC_algorithm`).
* **Completeness:** `AC_antiunif_is_complete` (theories `antiunif_AC_completeness`, `antiunif_AC_compl_rules`, `antiunif_AC_compl_lat` and `antiunif_AC_compl_main`).
* **Conservativity:** without A symbols, `antiunifyAC` equals the commutative algorithm `antiunifyC` (`antiunifyAC_C_equivalence`, theory `antiunif_AC_conservativity`), and on C-free input it equals the syntactic algorithm `antiunify` (`antiunifyAC_syntactic_equivalence`). As corollaries, soundness and completeness of the C and syntactic algorithms are obtained again through the AC algorithm (theories `antiunif_AC_C_corollaries` and `antiunif_AC_Synt_corollaries`).

The top theory is `antiunif_AC_Synt_corollaries`. A replay with `proveit` of its whole import chain (30 theories) proved all 2845 formulas, with PVS 8.1 on December 28, 2026. See [antiunif_AC_Synt_corollaries.summary](antiunif_AC_Synt_corollaries.summary).

The report also lists worked examples from the literature, checked against the algorithm. The folder [python_model](python_model) holds an executable Python model of the algorithm with tests, which generates the traces page.

## Contributors:  

* Thaynara Arielly de Lima  IME/UFG
* Marcos Mercandeli Rodrigues PPGMAT/IE/UnB
* Maria Júlia Dias  PPGINF/IE/UnB
* Temur Kutsia  RISC/JKU
* Mauricio Ayala-Rincon  IE/UnB-IME/UFG

## Previous version:

A previous version, available in the NASA PVS library, nasalib, part of the term rewriting library, can be found through the link  [TRS](https://github.com/nasa/pvslib/tree/31e3e700c4045925e5c48d42dadef61f7d1b964c/TRS). 

## References:

*A modular order-sorted equational generalization algorithm* \
María Alpuente, Santiago Escobar, Javier Espert, José Meseguer\
Information and Computation 235: 98-136, 2014. [Doi](https://doi.org/10.1016/j.ic.2014.01.006).

*Verification of an Anti-unification Algorithm in PVS* \
Mauricio Ayala-Rincón, Thaynara Arielly de Lima, Maria Júlia Dias Lima, Mariano M. Moscato, Temur Kutsia\
NFM 2025: 54-71.  [Doi](https://doi.org/10.1007/978-3-031-93706-4_4). 

*Anti-unification and Generalization: A Survey* \
David M. Cerna and Temur Kutsia\
IJCAI 2023  [Doi](https://doi.org/10.24963/ijcai.2023/736); ArXiv [Doi](https://arxiv.org/pdf/2302.00277). 

*Transformational systems and the algebraic structure of atomic formulas* \
John C. Reynolds\
Machine Intelligence 5 (1), pp. 135–151. [pdf](https://www.cs.cmu.edu/afs/cs/user/jcr/ftp/transysalg.pdf)               

*A note on inductive generalization* \
Gordon D. Plotkin\
Machine intelligence 5 (1), 153-163. [pdf](https://homepages.inf.ed.ac.uk/gdp/publications/MI5_note_ind_gen.pdf)

 
