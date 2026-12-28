# Anti-unification in PVS

This repository includes the verification of syntactic, commutative, and associative, commutative and associative-commutative anti-unification functional algorithms in the Prototype Verification System.

The development contains the specifications of syntactic, commutative, and A+C+AC anti-unification algorithms and proofs of their soundness and completeness.  In addition, it includes a proof of functional equivalence of the commutative algorithm and the syntactic algorithm, for C-free problems, and of the AC algorithm and the C-algorithm for A-free problems, and of the AC algorithm and the syntactic algorithm for A-free and C-free problems (conservativeness). 

The hierarchy of the syntactic and commutative development is given in the file [hierarchy_PVS-antiunif.pdf](hierarchy_PVS-antiunif.pdf), and running examples can be visualized through the files [traces.pdf](traces.pdf) and [traces.html](traces.html).
The hierarchy of the whole development, including the AC case, is given in the file [report_AC/AC_antiunif_report.pdf](report_AC/AC_antiunif_report.pdf), and running examples can be visualized through the file [python_model/traces_AC.html](python_model/traces_AC.html).

## Contributors:  

* Thaynara Arielly de Lima  IME/UFG
* Marcos Mercandeli Rodrigues PPGMAT/IE/UnB
* Maria Júlia Dias  PPGINF/IE/UnB
* Temur Kutsia  RISC/JKU
* Mauricio Ayala-Rincon  IE/UnB-IME/UFG

## Previous version:

A previous version, available in the NASA PVS library, nasalib, part of the term rewriting library, can be found through the link  [TRS](https://github.com/nasa/pvslib/tree/31e3e700c4045925e5c48d42dadef61f7d1b964c/TRS). 

## References:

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

 
