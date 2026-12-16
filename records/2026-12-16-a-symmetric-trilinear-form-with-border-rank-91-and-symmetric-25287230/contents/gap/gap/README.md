# A symmetric trilinear form with border rank 91 and symmetric border rank 92

Preprint of 16 December 2026, not peer reviewed. DOI [10.5281/zenodo.25287230](https://doi.org/10.5281/zenodo.25287230). The proposed ordinary and symmetric border ranks are 91 and 92 on the same 90-variable rational cubic over both the complex and real numbers. Section 2 specifies every input. The proof behind the calculation is in Sections 3–14. Section 15 lists the finite assertions. Section 16 varies the added coefficient. Sections 17–19 prove that adjoining independent cubes gives ranks $n+1,n+2$ at full unfolding rank $n$ for every $n\ge90$ and give the resulting statement about secant varieties. Section 20 works over the complex numbers. It proves a comparison for tensors spanned by smoothable schemes and determines both smoothable ranks and both cactus ranks of the complex examples.

## Reproduction

Use a Python environment with NumPy and python-flint. The tested environment was Python 3.12.13, NumPy 2.5.5 and python-flint 0.9.0 on an Apple M5 Max. In the extracted directory containing this file run

~~~sh
shasum -a 256 -c SHA256SUMS
cd verify
python3 check.py
python3 stress.py
~~~

Allow several GB of free memory and several minutes for both scripts. Timings appear in the logs. Assertions must be on. The two final lines, respectively, are

~~~text
All rational and residue-field assertions in the first calculation hold.
Independent calculations and stress assertions hold.
~~~

The first script uses rational column reflections and exact finite linear algebra in characteristic 1009. The second reconstructs the reflected rows with rational matrices, changes the order of the five blocks, uses a different reference coordinate, works with polynomial identities directly and tests the affine equations by compatible slices. Both scripts check the integer table digest. The second compares the table with the printed coefficients and compares all rational rows, weights and labels to the first construction. It tests the uncompressed fourth moment, 21 corruptions and refusal of optimized Python. The implementations share FLINT and the same integer input table. The calculations do not check the logical deductions in the manuscript.

The archive includes the PDF, its Markdown and TikZ source, exact scripts, input rows, search record and replay logs. This manuscript has not been peer reviewed. No priority claim is made.
